module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bowling, John D. Martin, David
   Abel, Will Dabney, "Settling the Reward Hypothesis", arXiv:2212.10420,
   https://arxiv.org/abs/2212.10420. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Bowling, John D. Martin, David Abel,
Will Dabney, "Settling the Reward Hypothesis", arXiv:2212.10420 (v2),
https://arxiv.org/abs/2212.10420. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2212_10420.Foundations
public import Papers.arxiv_2212_10420.VNMUtility

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Markov Reward Theorem, Temporal γ-Indifference, and Objective Goals

Formalization of Section 4 (preference-difference observations, Example 1, and Theorem 4.1,
), Section 5 (Objective Goals, ,
, ), Appendix A
(Section 8, proof of the Markov Reward Theorem), Section 11 (POMDP state-action designer
observations), and Section 14 (Constant Discounting) of Bowling, Martin, Abel, and Dabney,
*Settling the Reward Hypothesis* (`arXiv:2212.10420v2`,
`icml_paper.tex`).

## Main declarations

- `sub_eq_sub_iff_indiff_half_mix`,
  `sub_eq_mul_sub_iff_indiff_scaled_mix`,
  `isTemporalGammaIndifferent_iff_sub_prependTrans`: encoding equal and
  multiplicatively scaled utility differences as mixture indifferences, and characterizing
  Temporal `γ`-Indifference via transition-prepended utility differences (Section 4,
  lines 290–344).
- `isTemporalGammaIndifferent_const_one_iff`,
  `IsTemporalGammaIndifferent.indiff_half_mix_dirac_of_const_one`: Example 1
  (`γ(t) = 1`, Section 4, lines 348–354).
- `IsMarkovRewardUtility`,
  `markov_reward_theorem_for_gamma`,
  `markov_reward_theorem`,
  `markov_reward_unique_pos_scale`,
  `markov_discount_unique_of_reward_ne_zero`,
  `rewardHypothesisHolds_of_axioms`: the Markov Reward Theorem (existence,
  recursion, expectation representation, uniqueness up to a positive scale factor, discount
  uniqueness, and implication of the Reward Hypothesis, Section 4, Theorem 4.1 and Appendix A).
- `objectiveNStepValue_eq_expect_sum_prediscounted`,
  `objective_reward_hypothesis_of_axioms`,
  `not_objectivePolicyStrictPrefReward_self`,
  `objectivePolicyPrefGoal_self`,
  `objective_strict_ineq_assumption_counterexample`,
  `pomdp_objective_markov_reward`: Objective Goals, Section 5 Assumption 6 strict-inequality
  counterexample, and POMDP state-action designer specialization (Section 5 and Section 11).
- `discountedReturn_const`,
  `constant_discount_markov_reward`: Constant Discounting specialization
  (Section 14).
- `nonvacuity_markov_reward_witness`: non-degenerate intended-domain witness
  jointly satisfying all hypotheses of the Markov Reward Theorem.

## Source correspondence

Corresponds to `icml_paper.tex` (`arXiv:2212.10420v2`):
- Section 4 (lines 290–378, ,
  ) and Section 8 / Appendix A (lines 726–775):
  `sub_eq_sub_iff_indiff_half_mix`,
  `sub_eq_mul_sub_iff_indiff_scaled_mix`,
  `isTemporalGammaIndifferent_iff_sub_prependTrans`,
  `isTemporalGammaIndifferent_const_one_iff`,
  `IsTemporalGammaIndifferent.indiff_half_mix_dirac_of_const_one`,
  `IsMarkovRewardUtility`,
  `markov_reward_theorem_for_gamma`,
  `markov_reward_theorem`,
  `markov_reward_unique_pos_scale`,
  `markov_discount_unique_of_reward_ne_zero`,
  `rewardHypothesisHolds_of_axioms`.
- Section 5 (, ,
  , lines 384–441):
  `objectiveNStepValue_eq_expect_sum_prediscounted`,
  `objective_reward_hypothesis_of_axioms`,
  `not_objectivePolicyStrictPrefReward_self`,
  `objectivePolicyPrefGoal_self`,
  `objective_strict_ineq_assumption_counterexample`.
- Section 11 (lines 1076–1082): `pomdp_objective_markov_reward`.
- Section 14 (lines 1112–1118): `discountedReturn_const`,
  `constant_discount_markov_reward`.

## Formalization Notes

1. **Section 5, Assumption 6 (, `icml_paper.tex`
   line 432)**: The paper writes the weak objective-reward preference $\pi_1 \succsim_r \pi_2$
   using the strict inequality $\exists N, \forall n \ge N, V^{\pi_1}_n > V^{\pi_2}_n$ rather than
   $V^{\pi_1}_n \ge V^{\pi_2}_n$. Because the literal strict inequality is irreflexive while
   `ObjectivePolicyPrefGoal pref D` is reflexive under `IsCompletePref pref`, the literal strict
   form cannot coincide with `ObjectivePolicyPrefGoal pref D` for any `(r, γ)` whenever `Pol` is
   nonempty (`not_objectivePolicyStrictPrefReward_self`, `objectivePolicyPrefGoal_self`,
   `objective_strict_ineq_assumption_counterexample`). The repaired weak-inequality form (together
   with the strict-preference correspondence) is proved in `objective_reward_hypothesis_of_axioms`.
-/

public section

namespace Papers.arxiv_2212_10420

open Convexity Order GameTheory

/-! ### Section 4: Encoding Preference Magnitude Differences & Example 1 -/

section PreferenceDifferences

variable {α T : Type*}

/-- **Equal preference difference observation** (Section 4, lines 290–304):
Under a representing mixture-affine utility `u`, the utility difference `u A - u B` equals
`u C - u D` if and only if the uniform mixture `(1/2) A + (1/2) D` is indifferent to
`(1/2) B + (1/2) C`. -/
theorem sub_eq_sub_iff_indiff_half_mix
    {pref : FinDist α → FinDist α → Prop} {u : FinDist α → ℝ}
    (hrep : RepresentsPref pref u) (hu : IsMixtureAffine u)
    (A B C D : FinDist α) :
    u A - u B = u C - u D ↔
      Indiff pref
        (FinDist.mix (1 / 2) (by norm_num) (by norm_num) A D)
        (FinDist.mix (1 / 2) (by norm_num) (by norm_num) B C) := by
  rw [indiff_iff, Order.representsPreference_iff.mp hrep,
    Order.representsPreference_iff.mp hrep, and_comm, ← le_antisymm_iff,
    isMixtureAffine_iff_binary.mp hu (1 / 2) (by norm_num) (by norm_num) A D,
    isMixtureAffine_iff_binary.mp hu (1 / 2) (by norm_num) (by norm_num) B C]
  constructor <;> intro h <;> linarith

/-- **Multiplicatively scaled preference difference observation** (Section 4, lines 306–317):
Under a representing mixture-affine utility `u` and scale factor `α_scale ≥ 0`,
`u A - u B = α_scale * (u C - u D)` if and only if
`(1 / (α_scale + 1)) A + (α_scale / (α_scale + 1)) D` is indifferent to
`(1 / (α_scale + 1)) B + (α_scale / (α_scale + 1)) C`. -/
theorem sub_eq_mul_sub_iff_indiff_scaled_mix
    {pref : FinDist α → FinDist α → Prop} {u : FinDist α → ℝ}
    (hrep : RepresentsPref pref u) (hu : IsMixtureAffine u)
    {α_scale : ℝ} (hα : 0 ≤ α_scale) (A B C D : FinDist α) :
    u A - u B = α_scale * (u C - u D) ↔
      Indiff pref
        (FinDist.mix (1 / (α_scale + 1)) (inv_add_one_nonneg hα) (inv_add_one_le_one hα) A D)
        (FinDist.mix (1 / (α_scale + 1)) (inv_add_one_nonneg hα) (inv_add_one_le_one hα) B C) := by
  have hpos : 0 < α_scale + 1 := by linarith
  have hne : α_scale + 1 ≠ 0 := hpos.ne'
  rw [indiff_iff, Order.representsPreference_iff.mp hrep,
    Order.representsPreference_iff.mp hrep, and_comm, ← le_antisymm_iff,
    isMixtureAffine_iff_binary.mp hu (1 / (α_scale + 1))
      (inv_add_one_nonneg hα) (inv_add_one_le_one hα) A D,
    isMixtureAffine_iff_binary.mp hu (1 / (α_scale + 1))
      (inv_add_one_nonneg hα) (inv_add_one_le_one hα) B C,
    one_sub_inv_add_one α_scale hα]
  constructor
  · intro h
    apply mul_right_cancel₀ hne
    calc
      (1 / (α_scale + 1) * u A + α_scale / (α_scale + 1) * u D) * (α_scale + 1) =
          u A + α_scale * u D := by
        field_simp [hne]
      _ = u B + α_scale * u C := by linarith
      _ = (1 / (α_scale + 1) * u B + α_scale / (α_scale + 1) * u C) * (α_scale + 1) := by
        field_simp [hne]
  · intro h
    have hmul := congr_arg (fun x : ℝ ↦ x * (α_scale + 1)) h
    have hL :
        (1 / (α_scale + 1) * u A + α_scale / (α_scale + 1) * u D) * (α_scale + 1) =
          u A + α_scale * u D := by
      field_simp [hne]
    have hR :
        (1 / (α_scale + 1) * u B + α_scale / (α_scale + 1) * u C) * (α_scale + 1) =
          u B + α_scale * u C := by
      field_simp [hne]
    linarith

/-- **Utility-difference characterization of Temporal `γ`-Indifference** (Section 4,
lines 320–344): Under a representing mixture-affine utility `u`, `pref` satisfies Temporal
`γ`-Indifference if and only if prepending any transition `t` scales utility differences by `γ t`:
`u (t · A) - u (t · B) = γ t * (u A - u B)`. -/
theorem isTemporalGammaIndifferent_iff_sub_prependTrans
    {pref : FinDist (List T) → FinDist (List T) → Prop}
    {u : FinDist (List T) → ℝ}
    (hrep : RepresentsPref pref u) (hu : IsMixtureAffine u)
    (γ : T → ℝ) (hγ : ∀ t, 0 ≤ γ t) :
    IsTemporalGammaIndifferent pref γ hγ ↔
      ∀ (A B : FinDist (List T)) (t : T),
        u (prependTrans t A) - u (prependTrans t B) = γ t * (u A - u B) := by
  rw [isTemporalGammaIndifferent_iff]
  refine ⟨fun h A B t ↦ ?_, fun h A B t ↦ ?_⟩
  · exact (sub_eq_mul_sub_iff_indiff_scaled_mix hrep hu (hγ t)
      (prependTrans t A) (prependTrans t B) A B).mpr (h A B t)
  · exact (sub_eq_mul_sub_iff_indiff_scaled_mix hrep hu (hγ t)
      (prependTrans t A) (prependTrans t B) A B).mp (h A B t)

/-- **Section 4, Example 1** (lines 348–354): When `γ(t) = 1` for all transitions `t`, Temporal
`γ`-Indifference states that `(1/2)(t · A) + (1/2) B ~ (1/2)(t · B) + (1/2) A` for all history
distributions `A, B` and transitions `t`. -/
theorem isTemporalGammaIndifferent_const_one_iff
    (pref : FinDist (List T) → FinDist (List T) → Prop) :
    IsTemporalGammaIndifferent pref (fun _ ↦ 1) (fun _ ↦ zero_le_one) ↔
      ∀ (A B : FinDist (List T)) (t : T),
        Indiff pref
          (FinDist.mix (1 / 2) (by norm_num) (by norm_num) (prependTrans t A) B)
          (FinDist.mix (1 / 2) (by norm_num) (by norm_num) (prependTrans t B) A) := by
  rw [isTemporalGammaIndifferent_iff]
  have h12 : (1 : ℝ) / ((1 : ℝ) + 1) = 1 / 2 := by norm_num
  have hmix : ∀ (X Y : FinDist (List T)),
      FinDist.mix (1 / ((1 : ℝ) + 1)) (inv_add_one_nonneg zero_le_one)
        (inv_add_one_le_one zero_le_one) X Y =
      FinDist.mix (1 / 2) (by norm_num) (by norm_num) X Y := by
    intro X Y
    ext h
    simp only [FinDist.mix_weights, h12]
  simp_rw [hmix]

/-- **Section 4, Example 1 on Dirac histories** (lines 349–352): When `γ(t) = 1` for all `t`,
Temporal `γ`-Indifference implies that for any two histories `h₁, h₂` and transition `t`,
`(1/2)(t :: h₁) + (1/2) h₂ ~ (1/2)(t :: h₂) + (1/2) h₁`. -/
theorem IsTemporalGammaIndifferent.indiff_half_mix_dirac_of_const_one
    {pref : FinDist (List T) → FinDist (List T) → Prop}
    (hT : IsTemporalGammaIndifferent pref (fun _ ↦ 1) (fun _ ↦ zero_le_one))
    (h₁ h₂ : List T) (t : T) :
    Indiff pref
      (FinDist.mix (1 / 2) (by norm_num) (by norm_num)
        (FinDist.dirac (t :: h₁)) (FinDist.dirac h₂))
      (FinDist.mix (1 / 2) (by norm_num) (by norm_num)
        (FinDist.dirac (t :: h₂)) (FinDist.dirac h₁)) := by
  have h := (isTemporalGammaIndifferent_const_one_iff pref).mp hT
    (FinDist.dirac h₁) (FinDist.dirac h₂) t
  rwa [prependTrans_dirac, prependTrans_dirac] at h

end PreferenceDifferences

/-! ### Section 4 & Appendix A: The Markov Reward Theorem -/

section MarkovRewardTheorem

variable {T : Type*}

/-- A utility functional `u : FinDist (List T) → ℝ` satisfies the Markov reward recursion with
reward function `r : T → ℝ` and transition-dependent discount function `γ : T → ℝ` if
`u(ε) = 0` and `u(t · h) = r(t) + γ(t) u(h)` for all transitions `t` and histories `h`
(Section 4, Theorem 4.1, lines 362–365). -/
def IsMarkovRewardUtility (u : FinDist (List T) → ℝ) (r γ : T → ℝ) : Prop :=
  u (FinDist.dirac []) = 0 ∧
    ∀ (t : T) (h : List T),
      u (FinDist.dirac (t :: h)) = r t + γ t * u (FinDist.dirac h)

/-- Definitional unfolding of `IsMarkovRewardUtility`. -/
theorem isMarkovRewardUtility_def (u : FinDist (List T) → ℝ) (r γ : T → ℝ) :
    IsMarkovRewardUtility u r γ =
      (u (FinDist.dirac []) = 0 ∧
        ∀ (t : T) (h : List T),
          u (FinDist.dirac (t :: h)) = r t + γ t * u (FinDist.dirac h)) := by
  unfold IsMarkovRewardUtility; rfl

/-- Characterization of `IsMarkovRewardUtility`. -/
@[simp, grind =]
theorem isMarkovRewardUtility_iff (u : FinDist (List T) → ℝ) (r γ : T → ℝ) :
    IsMarkovRewardUtility u r γ ↔
      u (FinDist.dirac []) = 0 ∧
        ∀ (t : T) (h : List T),
          u (FinDist.dirac (t :: h)) = r t + γ t * u (FinDist.dirac h) :=
  Iff.rfl

/-- On any Dirac history `h`, a utility satisfying `IsMarkovRewardUtility u r γ` evaluates to
`discountedReturn r γ h`. -/
theorem IsMarkovRewardUtility.apply_dirac {u : FinDist (List T) → ℝ} {r γ : T → ℝ}
    (hm : IsMarkovRewardUtility u r γ) (h : List T) :
    u (FinDist.dirac h) = discountedReturn r γ h := by
  rcases (isMarkovRewardUtility_iff u r γ).mp hm with ⟨hnil, hcons⟩
  induction h with
  | nil => rw [hnil, discountedReturn_nil]
  | cons t hs ih => rw [hcons t hs, ih, discountedReturn_cons]

/-- On a single-transition Dirac history `[t]`, a utility satisfying `IsMarkovRewardUtility u r γ`
evaluates to `r t`. -/
theorem IsMarkovRewardUtility.apply_dirac_singleton {u : FinDist (List T) → ℝ} {r γ : T → ℝ}
    (hm : IsMarkovRewardUtility u r γ) (t : T) :
    u (FinDist.dirac [t]) = r t := by
  rw [hm.apply_dirac [t], discountedReturn_singleton]

/-- Every mixture-affine utility satisfying `IsMarkovRewardUtility u r γ` equals the expected
discounted return `FinDist.expect (discountedReturn r γ)`. -/
theorem IsMarkovRewardUtility.apply_eq_expect_discountedReturn
    {u : FinDist (List T) → ℝ} {r γ : T → ℝ}
    (hu : IsMixtureAffine u) (hm : IsMarkovRewardUtility u r γ)
    (A : FinDist (List T)) :
    u A = FinDist.expect (discountedReturn r γ) A := by
  rw [isMixtureAffine_iff_eq_expect.mp hu A]
  congr 1
  ext h
  exact hm.apply_dirac h

/-- The expectation of `discountedReturn r γ` satisfies `IsMarkovRewardUtility`. -/
theorem isMarkovRewardUtility_expect_discountedReturn (r γ : T → ℝ) :
    IsMarkovRewardUtility (FinDist.expect (discountedReturn r γ)) r γ := by
  rw [isMarkovRewardUtility_iff]
  refine ⟨?_, fun t h ↦ ?_⟩
  · rw [FinDist.expect_dirac, discountedReturn_nil]
  · rw [FinDist.expect_dirac, FinDist.expect_dirac, discountedReturn_cons]

/-- For a mixture-affine utility `u`, `IsMarkovRewardUtility u r γ` holds if and only if
`u A = FinDist.expect (discountedReturn r γ) A` for all `A`. -/
theorem isMarkovRewardUtility_iff_eq_expect_discountedReturn
    {u : FinDist (List T) → ℝ} (hu : IsMixtureAffine u) (r γ : T → ℝ) :
    IsMarkovRewardUtility u r γ ↔
      ∀ A : FinDist (List T), u A = FinDist.expect (discountedReturn r γ) A := by
  constructor
  · exact fun hm A ↦ hm.apply_eq_expect_discountedReturn hu A
  · intro h
    rw [isMarkovRewardUtility_iff]
    refine ⟨?_, fun t hs ↦ ?_⟩
    · rw [h (FinDist.dirac []), FinDist.expect_dirac, discountedReturn_nil]
    · rw [h (FinDist.dirac (t :: hs)), h (FinDist.dirac hs),
        FinDist.expect_dirac, FinDist.expect_dirac, discountedReturn_cons]

/-- Under `IsMixtureAffine u` and `IsMarkovRewardUtility u r γ`, prepending a transition `t` to any
history distribution `A` satisfies `u (prependTrans t A) = r t + γ t * u A` (Appendix B,
line 802). -/
theorem IsMarkovRewardUtility.apply_prependTrans
    {u : FinDist (List T) → ℝ} {r γ : T → ℝ}
    (hu : IsMixtureAffine u) (hm : IsMarkovRewardUtility u r γ)
    (t : T) (A : FinDist (List T)) :
    u (prependTrans t A) = r t + γ t * u A := by
  rw [hm.apply_eq_expect_discountedReturn hu (prependTrans t A),
    hm.apply_eq_expect_discountedReturn hu A, expect_prependTrans]
  have hcons :
      (fun h : List T ↦ discountedReturn r γ (t :: h)) =
        fun h : List T ↦ r t + γ t * discountedReturn r γ h := by
    ext h
    exact discountedReturn_cons r γ t h
  rw [hcons, FinDist.expect_add, FinDist.expect_const, FinDist.expect_const_mul]

/-- **Theorem 4.1 (Fixed-`γ` Markov Reward Theorem)** (, lines 360–372
and Appendix A lines 726–775):
For a given transition-dependent discount function `γ : T → ℝ` with `∀ t, 0 ≤ γ t`, a binary
preference relation `pref` on `FinDist (List T)` satisfies the vNM rationality axioms (Axioms 1–4)
and Temporal `γ`-Indifference (Axiom 5) if and only if there exist a utility function
`u : FinDist (List T) → ℝ` and a Markov reward function `r : T → ℝ` such that `u([]) = 0`,
`u(t :: h) = r(t) + γ(t) u(h)` for all `t, h`, `u` represents `pref`, and `u` is mixture-affine. -/
theorem markov_reward_theorem_for_gamma
    {pref : FinDist (List T) → FinDist (List T) → Prop}
    (γ : T → ℝ) (hγ : ∀ t, 0 ≤ γ t) :
    (IsVNMPreference pref ∧ IsTemporalGammaIndifferent pref γ hγ) ↔
      ∃ (u : FinDist (List T) → ℝ) (r : T → ℝ),
        u (FinDist.dirac []) = 0 ∧
        (∀ (t : T) (h : List T),
          u (FinDist.dirac (t :: h)) = r t + γ t * u (FinDist.dirac h)) ∧
        (∀ A B : FinDist (List T), pref A B ↔ u B ≤ u A) ∧
        IsMixtureAffine u := by
  constructor
  · rintro ⟨hV, hTemp⟩
    obtain ⟨u₀, hrep₀, hu₀⟩ := exists_utility_of_isVNMPreference hV
    let c₀ : ℝ := u₀ (FinDist.dirac [])
    let u : FinDist (List T) → ℝ := fun A ↦ u₀ A - c₀
    have hu_nil : u (FinDist.dirac []) = 0 := sub_self c₀
    have hrep : RepresentsPref pref u := hrep₀.sub_const c₀
    have hu : IsMixtureAffine u := by
      rw [isMixtureAffine_iff_binary] at hu₀ ⊢
      intro p hp0 hp1 A B
      dsimp only [u]
      rw [hu₀ p hp0 hp1 A B]
      ring
    let r : T → ℝ := fun t ↦ u (FinDist.dirac [t])
    have hu_cons : ∀ (t : T) (h : List T),
        u (FinDist.dirac (t :: h)) = r t + γ t * u (FinDist.dirac h) := by
      intro t h
      have hdiff := (isTemporalGammaIndifferent_iff_sub_prependTrans hrep hu γ hγ).mp
        hTemp (FinDist.dirac h) (FinDist.dirac []) t
      rw [prependTrans_dirac, prependTrans_dirac, hu_nil] at hdiff
      dsimp only [r]
      linarith
    exact ⟨u, r, hu_nil, hu_cons, Order.representsPreference_iff.mp hrep, hu⟩
  · rintro ⟨u, r, hu_nil, hu_cons, hrep', hu⟩
    have hrep : RepresentsPref pref u := Order.representsPreference_iff.mpr hrep'
    have hm : IsMarkovRewardUtility u r γ :=
      (isMarkovRewardUtility_iff u r γ).mpr ⟨hu_nil, hu_cons⟩
    refine ⟨isVNMPreference_of_representsPref_of_isMixtureAffine hrep hu, ?_⟩
    rw [isTemporalGammaIndifferent_iff_sub_prependTrans hrep hu γ hγ]
    intro A B t
    rw [hm.apply_prependTrans hu t A, hm.apply_prependTrans hu t B]
    ring

/-- **Theorem 4.1 (Markov Reward Theorem)** (, lines 360–372):
A binary preference relation `pref` on `FinDist (List T)` satisfies the four vNM rationality
axioms (Axioms 1–4) and Temporal `γ`-Indifference (Axiom 5) for some discount function
`γ : T → [0, 1]` if and only if there exist a utility function `u : FinDist (List T) → ℝ`, a
Markov reward function `r : T → ℝ`, and a transition-dependent discount function `γ : T → [0, 1]`
such that `u([]) = 0`, `u(t :: h) = r(t) + γ(t) u(h)`, `u` represents `pref`, and
`u A = FinDist.expect (discountedReturn r γ) A` for all `A`. -/
theorem markov_reward_theorem
    {pref : FinDist (List T) → FinDist (List T) → Prop} :
    (∃ (γ : T → ℝ) (hγ0 : ∀ t, 0 ≤ γ t),
      (∀ t, γ t ≤ 1) ∧ IsVNMPreference pref ∧ IsTemporalGammaIndifferent pref γ hγ0) ↔
      ∃ (u : FinDist (List T) → ℝ) (r γ : T → ℝ),
        (∀ t, 0 ≤ γ t ∧ γ t ≤ 1) ∧
        u (FinDist.dirac []) = 0 ∧
        (∀ (t : T) (h : List T),
          u (FinDist.dirac (t :: h)) = r t + γ t * u (FinDist.dirac h)) ∧
        (∀ A B : FinDist (List T), pref A B ↔ u B ≤ u A) ∧
        (∀ A : FinDist (List T), u A = FinDist.expect (discountedReturn r γ) A) := by
  constructor
  · rintro ⟨γ, hγ0, hγ1, hV, hTemp⟩
    obtain ⟨u, r, hu_nil, hu_cons, hrep, hu⟩ :=
      (markov_reward_theorem_for_gamma γ hγ0).mp ⟨hV, hTemp⟩
    have hm : IsMarkovRewardUtility u r γ :=
      (isMarkovRewardUtility_iff u r γ).mpr ⟨hu_nil, hu_cons⟩
    exact ⟨u, r, γ, fun t ↦ ⟨hγ0 t, hγ1 t⟩, hu_nil, hu_cons, hrep,
      fun A ↦ hm.apply_eq_expect_discountedReturn hu A⟩
  · rintro ⟨u, r, γ, hγ, hu_nil, hu_cons, hrep, hexp⟩
    have hγ0 : ∀ t, 0 ≤ γ t := fun t ↦ (hγ t).1
    have hγ1 : ∀ t, γ t ≤ 1 := fun t ↦ (hγ t).2
    have hu_eq : u = FinDist.expect (discountedReturn r γ) := funext hexp
    have hu : IsMixtureAffine u := hu_eq ▸ isMixtureAffine_expect (discountedReturn r γ)
    obtain ⟨hV, hTemp⟩ :=
      (markov_reward_theorem_for_gamma γ hγ0).mpr ⟨u, r, hu_nil, hu_cons, hrep, hu⟩
    exact ⟨γ, hγ0, hγ1, hV, hTemp⟩

/-- **Theorem 4.1 (Uniqueness of Markov reward up to a positive scale factor)**
(, line 371 and Appendix A line 732):
If `(u₁, r₁, γ₁)` and `(u₂, r₂, γ₂)` are two mixture-affine Markov reward utility representations
of the same preference relation `pref` (with `u₁([]) = u₂([]) = 0`), then there exists a positive
scale factor `b > 0` such that `u₁ A = b * u₂ A` for all distributions `A` and `r₁ t = b * r₂ t`
for all transitions `t`. -/
theorem markov_reward_unique_pos_scale
    {pref : FinDist (List T) → FinDist (List T) → Prop}
    {u₁ u₂ : FinDist (List T) → ℝ} {r₁ r₂ γ₁ γ₂ : T → ℝ}
    (hrep₁ : RepresentsPref pref u₁) (hrep₂ : RepresentsPref pref u₂)
    (hu₁ : IsMixtureAffine u₁) (hu₂ : IsMixtureAffine u₂)
    (hm₁ : IsMarkovRewardUtility u₁ r₁ γ₁) (hm₂ : IsMarkovRewardUtility u₂ r₂ γ₂) :
    ∃ b : ℝ, 0 < b ∧
      (∀ A : FinDist (List T), u₁ A = b * u₂ A) ∧
      (∀ t : T, r₁ t = b * r₂ t) := by
  obtain ⟨a, b, hb, haff⟩ := vnm_utility_unique_pos_affine hrep₁ hrep₂ hu₁ hu₂
  rcases (isMarkovRewardUtility_iff u₁ r₁ γ₁).mp hm₁ with ⟨hnil₁, _⟩
  rcases (isMarkovRewardUtility_iff u₂ r₂ γ₂).mp hm₂ with ⟨hnil₂, _⟩
  have ha : a = 0 := by
    have h0 := haff (FinDist.dirac [])
    rw [hnil₁, hnil₂] at h0
    linarith
  have hu_eq : ∀ A : FinDist (List T), u₁ A = b * u₂ A := by
    intro A
    rw [haff A, ha, zero_add]
  refine ⟨b, hb, hu_eq, fun t ↦ ?_⟩
  have ht := hu_eq (FinDist.dirac [t])
  rwa [hm₁.apply_dirac_singleton t, hm₂.apply_dirac_singleton t] at ht

/-- **Theorem 4.1 (Uniqueness of the discount function `γ` when a non-zero reward exists)**
(, line 371):
If `(u₁, r₁, γ₁)` and `(u₂, r₂, γ₂)` are two mixture-affine Markov reward utility representations
of `pref` and there exists a transition `t₀` with `r₂ t₀ ≠ 0`, then `γ₁ t = γ₂ t` for every
transition `t : T`. -/
theorem markov_discount_unique_of_reward_ne_zero
    {pref : FinDist (List T) → FinDist (List T) → Prop}
    {u₁ u₂ : FinDist (List T) → ℝ} {r₁ r₂ γ₁ γ₂ : T → ℝ}
    (hrep₁ : RepresentsPref pref u₁) (hrep₂ : RepresentsPref pref u₂)
    (hu₁ : IsMixtureAffine u₁) (hu₂ : IsMixtureAffine u₂)
    (hm₁ : IsMarkovRewardUtility u₁ r₁ γ₁) (hm₂ : IsMarkovRewardUtility u₂ r₂ γ₂)
    {t₀ : T} (hr₀ : r₂ t₀ ≠ 0) :
    ∀ t : T, γ₁ t = γ₂ t := by
  obtain ⟨b, hb, hu_eq, hr_eq⟩ :=
    markov_reward_unique_pos_scale hrep₁ hrep₂ hu₁ hu₂ hm₁ hm₂
  rcases (isMarkovRewardUtility_iff u₁ r₁ γ₁).mp hm₁ with ⟨_, hcons₁⟩
  rcases (isMarkovRewardUtility_iff u₂ r₂ γ₂).mp hm₂ with ⟨_, hcons₂⟩
  intro t
  have h1 : u₁ (FinDist.dirac [t, t₀]) = r₁ t + γ₁ t * r₁ t₀ := by
    rw [hcons₁ t [t₀], hm₁.apply_dirac_singleton t₀]
  have h2 : u₂ (FinDist.dirac [t, t₀]) = r₂ t + γ₂ t * r₂ t₀ := by
    rw [hcons₂ t [t₀], hm₂.apply_dirac_singleton t₀]
  have hscale := hu_eq (FinDist.dirac [t, t₀])
  rw [h1, h2, hr_eq t, hr_eq t₀] at hscale
  have hmul : (γ₁ t - γ₂ t) * (b * r₂ t₀) = 0 := by linarith
  have hbr₀ : b * r₂ t₀ ≠ 0 := mul_ne_zero hb.ne' hr₀
  have hsub : γ₁ t - γ₂ t = 0 := (mul_eq_zero.mp hmul).resolve_right hbr₀
  linarith

/-- **Settling the Subjective-Goal Reward Hypothesis** (Section 2.2 ,
Section 4 Theorem 4.1, and Section 6 Conclusion line 703):
If a goal preference relation `pref` on `FinDist (List (O × A))` satisfies the four vNM rationality
axioms and Temporal `γ`-Indifference for `γ : O × A → [0, 1]`, then `RewardHypothesisHolds pref`
holds: there exist Markov reward `r` and discount `γ : O × A → [0, 1]` such that policy preference
under `pref` coincides with policy preference under `(r, γ)` in every environment. -/
theorem rewardHypothesisHolds_of_axioms {O A : Type*}
    {pref : FinDist (List (O × A)) → FinDist (List (O × A)) → Prop}
    {γ : O × A → ℝ} (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hV : IsVNMPreference pref) (hTemp : IsTemporalGammaIndifferent pref γ hγ0) :
    RewardHypothesisHolds pref := by
  obtain ⟨u, r, hu_nil, hu_cons, hrep, hu⟩ :=
    (markov_reward_theorem_for_gamma γ hγ0).mp ⟨hV, hTemp⟩
  have hm : IsMarkovRewardUtility u r γ :=
    (isMarkovRewardUtility_iff u r γ).mpr ⟨hu_nil, hu_cons⟩
  rw [rewardHypothesisHolds_iff]
  refine ⟨r, γ, fun t ↦ ⟨hγ0 t, hγ1 t⟩, fun e π₁ π₂ ↦ ?_⟩
  rw [policyPrefGoal_iff, policyPrefReward_iff]
  refine exists_congr fun N ↦ forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  rw [hrep (inducedHistDist e π₁ n) (inducedHistDist e π₂ n),
    hm.apply_eq_expect_discountedReturn hu (inducedHistDist e π₁ n),
    hm.apply_eq_expect_discountedReturn hu (inducedHistDist e π₂ n),
    ← nStepValue_def, ← nStepValue_def]

end MarkovRewardTheorem

/-! ### Section 5 & Section 11: Objective Goals and POMDP Designer Specialization -/

section ObjectiveGoals

variable {Obs Pol S A : Type*}

/-- **Section 5, Equation (2)** ( and
, lines 422–433):
The designer's `n`-step policy value `objectiveNStepValue D r γ π n` equals the expected cumulative
sum of the pre-discounted step rewards `r_i = (∏_{j < i} γ(o_j)) r(o_i)`. -/
theorem objectiveNStepValue_eq_expect_sum_prediscounted
    (D : Pol → ℕ → FinDist (List Obs)) (r γ : Obs → ℝ) (π : Pol) (n : ℕ) :
    objectiveNStepValue D r γ π n =
      FinDist.expect
        (fun h ↦ ∑ i : Fin h.length, prediscountedStepReward r γ h i) (D π n) := by
  rw [objectiveNStepValue_def]
  congr 1
  ext h
  exact discountedReturn_eq_sum_prediscountedStepReward r γ h

/-- **Section 5: Objective-Goal Markov Reward Theorem** (,
, lines 401–441):
If a designer's preference relation `pref` over distributions of designer observation histories
`FinDist (List Obs)` satisfies Axioms 1–5 with discount function `γ : Obs → [0, 1]`, then there
exists a Markov reward function `r : Obs → ℝ` such that both weak and strict asymptotic policy
preferences under `pref` coincide with weak and strict asymptotic comparisons of the expected sum
of pre-discounted objective rewards `V^π_n`. -/
theorem objective_reward_hypothesis_of_axioms
    {pref : FinDist (List Obs) → FinDist (List Obs) → Prop}
    (D : Pol → ℕ → FinDist (List Obs))
    {γ : Obs → ℝ} (hγ0 : ∀ o, 0 ≤ γ o) (hγ1 : ∀ o, γ o ≤ 1)
    (hV : IsVNMPreference pref) (hTemp : IsTemporalGammaIndifferent pref γ hγ0) :
    ∃ r : Obs → ℝ,
      (∀ o, 0 ≤ γ o ∧ γ o ≤ 1) ∧
      (∀ (π₁ π₂ : Pol),
        ObjectivePolicyPrefGoal pref D π₁ π₂ ↔
          ObjectivePolicyPrefReward D r γ π₁ π₂) ∧
      (∀ (π₁ π₂ : Pol),
        (∃ N : ℕ, ∀ n ≥ N, StrictPref pref (D π₁ n) (D π₂ n)) ↔
          ObjectivePolicyStrictPrefReward D r γ π₁ π₂) := by
  obtain ⟨u, r, hu_nil, hu_cons, hrep', hu⟩ :=
    (markov_reward_theorem_for_gamma γ hγ0).mp ⟨hV, hTemp⟩
  have hrep : RepresentsPref pref u := Order.representsPreference_iff.mpr hrep'
  have hm : IsMarkovRewardUtility u r γ :=
    (isMarkovRewardUtility_iff u r γ).mpr ⟨hu_nil, hu_cons⟩
  have hu_val : ∀ (π : Pol) (n : ℕ), u (D π n) = objectiveNStepValue D r γ π n := by
    intro π n
    rw [hm.apply_eq_expect_discountedReturn hu (D π n), ← objectiveNStepValue_def]
  refine ⟨r, fun o ↦ ⟨hγ0 o, hγ1 o⟩, fun π₁ π₂ ↦ ?_, fun π₁ π₂ ↦ ?_⟩
  · rw [objectivePolicyPrefGoal_iff, objectivePolicyPrefReward_iff]
    refine exists_congr fun N ↦ forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
    rw [hrep' (D π₁ n) (D π₂ n), hu_val π₁ n, hu_val π₂ n]
  · rw [objectivePolicyStrictPrefReward_iff]
    refine exists_congr fun N ↦ forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
    rw [strictPref_iff, Order.representsPreference_iff.mp hrep,
      Order.representsPreference_iff.mp hrep, not_le, and_iff_right_of_imp le_of_lt,
      hu_val π₁ n, hu_val π₂ n]

/-- The literal strict-inequality policy ordering in Section 5, Assumption 6
(, `icml_paper.tex` line 432) is irreflexive:
`ObjectivePolicyStrictPrefReward D r γ π π` is false for every policy `π`, reward `r`, and
discount `γ`. -/
theorem not_objectivePolicyStrictPrefReward_self
    (D : Pol → ℕ → FinDist (List Obs)) (r γ : Obs → ℝ) (π : Pol) :
    ¬ ObjectivePolicyStrictPrefReward D r γ π π := by
  rw [objectivePolicyStrictPrefReward_iff]
  rintro ⟨N, hN⟩
  exact lt_irrefl _ (hN N le_rfl)

/-- Under completeness (`IsCompletePref pref`), the weak objective-goal policy preference
`ObjectivePolicyPrefGoal pref D` is reflexive on every policy `π`. -/
theorem objectivePolicyPrefGoal_self
    {pref : FinDist (List Obs) → FinDist (List Obs) → Prop}
    (hComp : IsCompletePref pref) (D : Pol → ℕ → FinDist (List Obs)) (π : Pol) :
    ObjectivePolicyPrefGoal pref D π π := by
  rw [objectivePolicyPrefGoal_iff]
  exact ⟨0, fun n _ ↦ hComp.refl (D π n)⟩

/-- **Section 5, Assumption 6 strict-inequality typo counterexample**
(, `icml_paper.tex` line 432):
Because `ObjectivePolicyStrictPrefReward D r γ` is irreflexive while
`ObjectivePolicyPrefGoal pref D` is reflexive under `IsCompletePref pref`, the literal strict
inequality `∃ N, ∀ n ≥ N, V^{π₁}_n > V^{π₂}_n` cannot coincide with
`ObjectivePolicyPrefGoal pref D` for any `r, γ` whenever `Nonempty Pol`. The repaired
weak-inequality equivalence is proved in `objective_reward_hypothesis_of_axioms`. -/
theorem objective_strict_ineq_assumption_counterexample
    {pref : FinDist (List Obs) → FinDist (List Obs) → Prop}
    (hComp : IsCompletePref pref) (D : Pol → ℕ → FinDist (List Obs))
    [Nonempty Pol] (r γ : Obs → ℝ) :
    ¬ ∀ π₁ π₂ : Pol,
        ObjectivePolicyPrefGoal pref D π₁ π₂ ↔
          ObjectivePolicyStrictPrefReward D r γ π₁ π₂ := by
  intro hiff
  obtain ⟨π⟩ := ‹Nonempty Pol›
  exact not_objectivePolicyStrictPrefReward_self D r γ π
    ((hiff π π).mp (objectivePolicyPrefGoal_self hComp D π))

/-- **Section 11: POMDP State-Action Designer Observation Specialization** (lines 1076–1079):
When the environment is a POMDP and the designer observes state-action pairs `Obs = S × A`, if
Axioms 1–5 hold for the designer's preference relation over `FinDist (List (S × A))` with discount
`γ : S × A → [0, 1]`, then Theorem 4.1 yields a state-action Markov reward `r : S × A → ℝ` whose
expected discounted return induces both weak and strict designer policy preferences. -/
theorem pomdp_objective_markov_reward
    {pref : FinDist (List (S × A)) → FinDist (List (S × A)) → Prop}
    (D : Pol → ℕ → FinDist (List (S × A)))
    {γ : S × A → ℝ} (hγ0 : ∀ sa, 0 ≤ γ sa) (hγ1 : ∀ sa, γ sa ≤ 1)
    (hV : IsVNMPreference pref) (hTemp : IsTemporalGammaIndifferent pref γ hγ0) :
    ∃ r : S × A → ℝ,
      (∀ sa, 0 ≤ γ sa ∧ γ sa ≤ 1) ∧
      (∀ (π₁ π₂ : Pol),
        ObjectivePolicyPrefGoal pref D π₁ π₂ ↔
          ObjectivePolicyPrefReward D r γ π₁ π₂) ∧
      (∀ (π₁ π₂ : Pol),
        (∃ N : ℕ, ∀ n ≥ N, StrictPref pref (D π₁ n) (D π₂ n)) ↔
          ObjectivePolicyStrictPrefReward D r γ π₁ π₂) :=
  objective_reward_hypothesis_of_axioms D hγ0 hγ1 hV hTemp

end ObjectiveGoals

/-! ### Section 14: Constant Discounting Specialization -/

section ConstantDiscounting

variable {T : Type*}

/-- Under a constant discount factor `c`, the cumulative discounted return along a history `h`
equals `∑ i : Fin h.length, c ^ (i : ℕ) * r (h.get i)` (Section 14, lines 1112–1117). -/
theorem discountedReturn_const (r : T → ℝ) (c : ℝ) (h : List T) :
    discountedReturn r (fun _ ↦ c) h = ∑ i : Fin h.length, c ^ (i : ℕ) * r (h.get i) := by
  induction h with
  | nil => simp
  | cons t hs ih =>
    rw [discountedReturn_cons, ih]
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    have h0 : c ^ (0 : Fin (hs.length + 1)).1 * r ((t :: hs).get 0) = r t := by
      simp
    have hsucc : ∀ k : Fin hs.length,
        c ^ k.succ.1 * r ((t :: hs).get k.succ) = c * (c ^ k.1 * r (hs.get k)) := by
      intro k
      have hget : (t :: hs).get k.succ = hs.get k := rfl
      rw [hget]
      change c ^ (k.1 + 1) * r (hs.get k) = c * (c ^ k.1 * r (hs.get k))
      rw [pow_succ']
      ring
    rw [h0]
    congr 1
    simp_rw [hsucc, ← Finset.mul_sum]

/-- **Section 14: Constant-Discount Markov Reward Corollary** (lines 1112–1117):
If a preference relation `pref` on `FinDist (List T)` satisfies the vNM rationality axioms and
Temporal `γ`-Indifference with a constant discount `c ∈ [0, 1]`, then there exists a Markov reward
`r : T → ℝ` such that `pref` is represented by the expected exponentially discounted return
`FinDist.expect (fun h ↦ ∑ i : Fin h.length, c ^ (i : ℕ) * r (h.get i))`. -/
theorem constant_discount_markov_reward
    {pref : FinDist (List T) → FinDist (List T) → Prop}
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hV : IsVNMPreference pref)
    (hTemp : IsTemporalGammaIndifferent pref (fun _ ↦ c) (fun _ ↦ hc0)) :
    ∃ r : T → ℝ,
      (0 ≤ c ∧ c ≤ 1) ∧
      ∀ A B : FinDist (List T),
        pref A B ↔
          FinDist.expect (fun h ↦ ∑ i : Fin h.length, c ^ (i : ℕ) * r (h.get i)) B ≤
            FinDist.expect (fun h ↦ ∑ i : Fin h.length, c ^ (i : ℕ) * r (h.get i)) A := by
  obtain ⟨u, r, hu_nil, hu_cons, hrep, hu⟩ :=
    (markov_reward_theorem_for_gamma (fun _ ↦ c) (fun _ ↦ hc0)).mp ⟨hV, hTemp⟩
  have hm : IsMarkovRewardUtility u r (fun _ ↦ c) :=
    (isMarkovRewardUtility_iff u r (fun _ ↦ c)).mpr ⟨hu_nil, hu_cons⟩
  have hexp : ∀ D : FinDist (List T),
      u D = FinDist.expect (fun h ↦ ∑ i : Fin h.length, c ^ (i : ℕ) * r (h.get i)) D := by
    intro D
    rw [hm.apply_eq_expect_discountedReturn hu D]
    congr 1
    ext h
    exact discountedReturn_const r c h
  refine ⟨r, ⟨hc0, hc1⟩, fun A B ↦ ?_⟩
  rw [hrep A B, hexp A, hexp B]

end ConstantDiscounting

/-! ### Non-Vacuity & Joint Hypothesis Satisfiability Witness -/

section NonVacuity

/-- Concrete non-degenerate witness on observation-action space `Bool × Bool` with non-constant
reward `r` and non-constant discount `γ : Bool × Bool → [0, 1]` jointly satisfying all hypotheses
of Theorem 4.1 (`IsVNMPreference`, `IsTemporalGammaIndifferent`, non-trivial strict preference, and
`RewardHypothesisHolds`). -/
theorem nonvacuity_markov_reward_witness :
    ∃ (pref : FinDist (List (Bool × Bool)) → FinDist (List (Bool × Bool)) → Prop)
      (γ : Bool × Bool → ℝ) (hγ0 : ∀ t, 0 ≤ γ t),
      (∀ t, γ t ≤ 1) ∧
      IsVNMPreference pref ∧
      IsTemporalGammaIndifferent pref γ hγ0 ∧
      (∃ A B : FinDist (List (Bool × Bool)), StrictPref pref A B) ∧
      RewardHypothesisHolds pref := by
  let r : Bool × Bool → ℝ := fun oa ↦ if oa.1 then 2 else -1
  let γ : Bool × Bool → ℝ := fun oa ↦ if oa.2 then (1 / 2 : ℝ) else 1
  have hγ0 : ∀ t : Bool × Bool, 0 ≤ γ t := by
    intro t
    dsimp [γ]
    split_ifs <;> norm_num
  have hγ1 : ∀ t : Bool × Bool, γ t ≤ 1 := by
    intro t
    dsimp [γ]
    split_ifs <;> norm_num
  let u : FinDist (List (Bool × Bool)) → ℝ := FinDist.expect (discountedReturn r γ)
  let pref : FinDist (List (Bool × Bool)) → FinDist (List (Bool × Bool)) → Prop :=
    fun A B ↦ u B ≤ u A
  have hu : IsMixtureAffine u := isMixtureAffine_expect (discountedReturn r γ)
  have hm : IsMarkovRewardUtility u r γ := isMarkovRewardUtility_expect_discountedReturn r γ
  rcases (isMarkovRewardUtility_iff u r γ).mp hm with ⟨hu_nil, hu_cons⟩
  have hboth : IsVNMPreference pref ∧ IsTemporalGammaIndifferent pref γ hγ0 :=
    (markov_reward_theorem_for_gamma γ hγ0).mpr
      ⟨u, r, hu_nil, hu_cons, fun _ _ ↦ Iff.rfl, hu⟩
  have hrep : RepresentsPref pref u := Order.representsPreference_iff.mpr fun _ _ ↦ Iff.rfl
  have hstrict : ∃ A B : FinDist (List (Bool × Bool)), StrictPref pref A B := by
    refine ⟨FinDist.dirac [(true, true)], FinDist.dirac [(false, true)], ?_⟩
    rw [strictPref_iff, Order.representsPreference_iff.mp hrep,
      Order.representsPreference_iff.mp hrep, not_le, and_iff_right_of_imp le_of_lt]
    change FinDist.expect (discountedReturn r γ) (FinDist.dirac [(false, true)]) <
      FinDist.expect (discountedReturn r γ) (FinDist.dirac [(true, true)])
    rw [FinDist.expect_dirac, FinDist.expect_dirac, discountedReturn_singleton,
      discountedReturn_singleton]
    dsimp only [r]
    norm_num
  exact ⟨pref, γ, hγ0, hγ1, hboth.1, hboth.2, hstrict,
    rewardHypothesisHolds_of_axioms hγ0 hγ1 hboth.1 hboth.2⟩

end NonVacuity

end Papers.arxiv_2212_10420

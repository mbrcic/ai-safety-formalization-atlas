/-
Copyright (c) 2026 AI Safety Formalization Atlas contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.Linarith
public import Papers.arxiv_2212_10420.MarkovReward

/-!
# The reward hypothesis does not need Axiom 5

Written in this repository, beside the vendored `Papers.arxiv_2212_10420`.

Bowling, Martin, Abel and Dabney (*Settling the Reward Hypothesis*, ICML 2023) prove that a
preference over distributions of histories satisfies their Axioms 1 to 5 exactly when it is the
expected value of a Markov reward (Theorem 4.1). Their conclusion (p. 8) puts it as "the reward
hypothesis for Markov reward functions holds if and only if Axioms 1-5 are satisfied". The reward
hypothesis is their Assumption 4, which compares policies, not distributions. For it the axioms are
sufficient (`Papers.arxiv_2212_10420.rewardHypothesisHolds_of_axioms`) and not necessary.

The reason is that two policies are always compared at the same number of steps. So the policies
never test the preference between histories of different lengths, and Axiom 5 does.

* `exists_rewardHypothesisHolds_forall_not_isTemporalGammaIndifferent`: a preference with Axioms 1
  to 4 for which the hypothesis holds and Axiom 5 fails for every discount.
-/

public section

namespace Papers.arxiv_2212_10420

variable {O A : Type*}

/-- The utility that pays for having exactly one step. -/
private noncomputable def oneStep : List (O × A) → ℝ := fun h ↦ if h.length = 1 then 1 else 0

private theorem expect_oneStep (e : Environment O A) (π : Policy O A) (n : ℕ) :
    FinDist.expect oneStep (inducedHistDist e π n) = if n = 1 then 1 else 0 := by
  have h : ∀ x ∈ (inducedHistDist e π n).weights.support, x.length = n := fun x hx ↦ by
    by_contra hne
    exact Finsupp.mem_support_iff.1 hx (by rw [inducedHistDist_apply, if_neg hne])
  rw [← FinDist.expect_const (if n = 1 then 1 else 0) (inducedHistDist e π n)]
  exact le_antisymm (FinDist.expect_mono_on fun x hx ↦ by rw [oneStep, h x hx])
    (FinDist.expect_mono_on fun x hx ↦ by rw [oneStep, h x hx])

/-- **The reward hypothesis can hold while Axiom 5 fails for every discount.** The preference
satisfies Axioms 1 to 4. -/
theorem exists_rewardHypothesisHolds_forall_not_isTemporalGammaIndifferent [Nonempty O]
    [Nonempty A] : ∃ pref : FinDist (List (O × A)) → FinDist (List (O × A)) → Prop,
      IsVNMPreference pref ∧ RewardHypothesisHolds pref ∧
        ∀ (γ : O × A → ℝ) (hγ : ∀ t, 0 ≤ γ t), ¬ IsTemporalGammaIndifferent pref γ hγ := by
  obtain ⟨t⟩ : Nonempty (O × A) := inferInstance
  refine ⟨fun D E ↦ FinDist.expect oneStep E ≤ FinDist.expect oneStep D,
    vnm_utility_theorem_expect.2 ⟨oneStep, fun _ _ ↦ Iff.rfl⟩, ?_, fun γ hγ h ↦ ?_⟩
  · refine (rewardHypothesisHolds_iff _).2 ⟨0, 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun e π₁ π₂ ↦ ?_⟩
    have hv : ∀ (π : Policy O A) (n : ℕ), nStepValue e π 0 0 n = 0 := fun π n ↦ by
      have : discountedReturn (0 : O × A → ℝ) 0 = fun _ ↦ 0 := by
        funext h
        cases h <;> simp [discountedReturn_nil, discountedReturn_cons]
      rw [nStepValue_def, this, FinDist.expect_const]
    rw [policyPrefGoal_iff, policyPrefReward_iff]
    simp only [expect_oneStep, hv, le_refl]
  · have h' := (isTemporalGammaIndifferent_iff_sub_prependTrans (u := FinDist.expect oneStep)
      (fun _ _ ↦ Iff.rfl) (isMixtureAffine_expect _) γ hγ).1 h (FinDist.dirac [t])
      (FinDist.dirac []) t
    simp only [expect_prependTrans, FinDist.expect_dirac, oneStep, List.length_cons,
      List.length_nil] at h'
    norm_num at h'
    linarith [hγ t]

end Papers.arxiv_2212_10420

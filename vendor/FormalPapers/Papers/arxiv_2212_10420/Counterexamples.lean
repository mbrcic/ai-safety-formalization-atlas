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

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Challenges to the Reward Hypothesis

Formalization of the counterexamples and challenges to the reward hypothesis from Sections 6.2
and 7.2 of Bowling, Martin, Abel, and Dabney, *Settling the Reward Hypothesis*
(`arXiv:2212.10420v2`, `icml_paper.tex`). Section 12 (Axiom 8,
Sequential Consistency) is formalized in `Papers.arxiv_2212_10420.SequentialConsistency`.

## Main declarations

- **Expected-utility vNM preferences**:
  `expectPref`, `isCompletePref_expectPref`, `isTransitivePref_expectPref`,
  `isIndependentPref_expectPref`, `isContinuousPref_expectPref`, `isVNMPreference_expectPref`.
- **Section 6.2 — Steady State counterexample (Figure 1a)**:
  `steadyStateEnv`, `steadyStatePolicy21`, `steadyStatePolicy22`,
  `inducedHistDist_steadyStatePolicy21`, `inducedHistDist_steadyStatePolicy22`,
  `steadyState_inducedHistDist_eq`, `steadyState_policyPrefGoal_iff`,
  `steadyState_nStepValue_eq`, `steadyState_no_strict_policyPrefReward`.
- **Section 6.2 — Entailment counterexample (Figure 1b)**:
  `not_isTemporalGammaIndifferent_of_pref_reversal`,
  `entailment_two_prefix_no_temporal_gamma_indifferent`,
  `entailment_single_prefix_gamma_one_indiff`, `entailmentDistA`, `entailmentDistB`,
  `entailmentTrans1`, `entailmentTrans2`, `entailmentUtility`, `entailmentPref`,
  `isVNMPreference_entailmentPref`, `entailmentPref_strictPref_trans1`,
  `entailmentPref_strictPref_trans2`, `not_isTemporalGammaIndifferent_entailmentPref`,
  `entailmentEnv`, `entailmentPolicy12`, `entailmentPolicy21`, `entailmentPolicy11`,
  `entailmentPolicy22`, `entailmentEnv_inducedHistDist_two`,
  `entailmentEnv_opposing_policies_preferred`.
- **Section 7.2 — Constrained MDPs (Figure 2)**:
  `cmdpHistLL`, `cmdpHistLR`, `cmdpHistRL`, `cmdpHistRR`, `cmdpReward1`, `cmdpReward2`,
  `cmdpFeasible`, `cmdpPref`, `isCompletePref_cmdpPref`, `isTransitivePref_cmdpPref`,
  `not_isIndependentPref_cmdpPref`, `cmdp_continuity_literal_C_RR_is_feasible`,
  `cmdp_continuity_repaired_infeasible_C`, `not_isContinuousPref_cmdpPref`.
- **Section 7.2 — Risk-sensitive variance-penalized return**:
  `undiscountedReturn`, `meanReturn`, `returnVariance`, `variancePenalizedUtility`,
  `riskPref`, `riskStepReward`, `riskPref_not_isIndependentPref`,
  `riskPref_not_isTemporalGammaIndifferent`, `riskPref_two_step_opposite_action_optimal`,
  `twoStepMarkovRiskDist`, `riskPref_two_step_opposite_beats_all_markov`.

## Source correspondence

Corresponds to `icml_paper.tex` (`arXiv:2212.10420v2`):
- Section 6.2 (, , lines 573–589).
- Section 7.2 (, lines 655–693).

## Formalization Notes

- **Section 6.2, Entailment single-prefix remark (line 588)**: For a single pair $(A, B)$ and
  single transition $t$, if $A \succ B$ with equal utility differences
  $u(t \cdot A) - u(t \cdot B) = u(A) - u(B) > 0$, choosing $\gamma(t) = 1$ makes the two mixtures
  in Axiom 5 indifferent (`entailment_single_prefix_gamma_one_indiff`). Axiom 5 fails whenever
  either $B \succsim A$ while $t \cdot A \succ t \cdot B$
  (`not_isTemporalGammaIndifferent_of_pref_reversal`), or when entailment requires opposing
  second-step actions after both $t_1 = (s_1, a_1)$ and $t_2 = (s_1, a_2)$ simultaneously
  (`entailment_two_prefix_no_temporal_gamma_indifferent`).
- **Section 7.2, Constrained MDP continuity example (lines 676–679)**: Line 676 selects $C = RR$
  and line 677 states that "$C$ is infeasible", whereas in Figure 2 (`figures/cmdp.pdf`),
  $r_2(RR) = 1 \ge 0$ so $C = RR$ is feasible and indifferent to $B$
  (`cmdp_continuity_literal_C_RR_is_feasible`). Taking $C = LL$ (where $r_2(LL) = -1 < 0$)
  validates $A \succ B \succ C$ and the absence of any indifferent mixture
  (`cmdp_continuity_repaired_infeasible_C`, `not_isContinuousPref_cmdpPref`).
-/

public section

namespace Papers.arxiv_2212_10420

open Convexity Order GameTheory

/-! ### Expected-Utility vNM Preferences -/

section ExpectPref

variable {α : Type*}

/-- Weak preference relation on `FinDist α` induced by comparing the expected value of `u`. -/
def expectPref (u : α → ℝ) (A B : FinDist α) : Prop := FinDist.expect u B ≤ FinDist.expect u A

/-- Definitional unfolding of `expectPref`. -/
theorem expectPref_def (u : α → ℝ) (A B : FinDist α) :
    expectPref u A B = (FinDist.expect u B ≤ FinDist.expect u A) := by
  unfold expectPref; rfl

/-- Characterization of `expectPref`. -/
@[simp, grind =]
theorem expectPref_iff (u : α → ℝ) (A B : FinDist α) :
    expectPref u A B ↔ FinDist.expect u B ≤ FinDist.expect u A := by
  rw [expectPref_def]

/-- Strict preference under `expectPref u` holds iff expected utility is strictly larger. -/
theorem strictPref_expectPref_iff (u : α → ℝ) (A B : FinDist α) :
    StrictPref (expectPref u) A B ↔ FinDist.expect u B < FinDist.expect u A := by
  rw [strictPref_iff, expectPref_iff, expectPref_iff, not_le]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

/-- Indifference under `expectPref u` holds iff expected utilities are equal. -/
theorem indiff_expectPref_iff (u : α → ℝ) (A B : FinDist α) :
    Indiff (expectPref u) A B ↔ FinDist.expect u A = FinDist.expect u B := by
  change (expectPref u A B ∧ expectPref u B A) ↔ FinDist.expect u A = FinDist.expect u B
  rw [expectPref_iff, expectPref_iff]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Every expected-utility preference relation satisfies all four vNM rationality axioms. -/
theorem isVNMPreference_expectPref (u : α → ℝ) : IsVNMPreference (expectPref u) :=
  GameTheory.isVNMPreference_of_representsPreference_of_isAffineMap
    (Order.representsPreference_iff.mpr (expectPref_iff u)) (isMixtureAffine_expect u)

/-- Expected-utility preferences satisfy Completeness (Axiom 1). -/
theorem isCompletePref_expectPref (u : α → ℝ) : IsCompletePref (expectPref u) := by
  rw [isCompletePref_iff]
  intro A B
  simp only [expectPref_iff]
  exact le_total (FinDist.expect u B) (FinDist.expect u A)

/-- Expected-utility preferences satisfy Transitivity (Axiom 2). -/
theorem isTransitivePref_expectPref (u : α → ℝ) : IsTransitivePref (expectPref u) := by
  rw [isTransitivePref_iff]
  intro _ _ _ hAB hBC
  simp only [expectPref_iff] at hAB hBC ⊢
  exact le_trans hBC hAB

/-- Expected-utility preferences satisfy Independence (Axiom 3). -/
theorem isIndependentPref_expectPref (u : α → ℝ) : IsIndependentPref (expectPref u) :=
  (isVNMPreference_expectPref u).independent

/-- Expected-utility preferences satisfy Continuity (Axiom 4). -/
theorem isContinuousPref_expectPref (u : α → ℝ) : IsContinuousPref (expectPref u) :=
  (isVNMPreference_expectPref u).continuous

end ExpectPref

/-! ### Section 6.2: Steady State Counterexample (Figure 1a) -/

section SteadyState

/-- The two-state, two-action steady-state environment from Figure 1a. Here `false` represents
the initial left state $s_0$, `true`
represents the absorbing right state $s_1$, action `false` represents $a_1$, and action `true`
represents $a_2$. Taking action $a_2$ (`true`) in state $s_0$ (`false`) self-loops to $s_0$; all
other state-action pairs transition to $s_1$. -/
noncomputable def steadyStateEnv (h : List (Bool × Bool)) : FinDist Bool :=
  match h.reverse with
  | [] => FinDist.dirac false
  | (false, true) :: _ => FinDist.dirac false
  | _ :: _ => FinDist.dirac true

/-- Definitional unfolding of `steadyStateEnv`. -/
theorem steadyStateEnv_def (h : List (Bool × Bool)) :
    steadyStateEnv h =
      match h.reverse with
      | [] => FinDist.dirac false
      | (false, true) :: _ => FinDist.dirac false
      | _ :: _ => FinDist.dirac true := by
  unfold steadyStateEnv; rfl

/-- At the empty history, `steadyStateEnv` starts deterministically in state $s_0$ (`false`). -/
@[simp]
theorem steadyStateEnv_nil : steadyStateEnv [] = FinDist.dirac false := by
  rw [steadyStateEnv_def]; rfl

/-- After any history ending in transition $(s_0, a_2) = (\mathrm{false}, \mathrm{true})$,
`steadyStateEnv` transitions deterministically to $s_0$ (`false`). -/
@[simp]
theorem steadyStateEnv_append_false_true (h : List (Bool × Bool)) :
    steadyStateEnv (h ++ [(false, true)]) = FinDist.dirac false := by
  simp [steadyStateEnv_def]

/-- On the repeated history `List.replicate n (false, true)`, `steadyStateEnv` always outputs
$\mathrm{dirac}\,\mathrm{false}$. -/
@[simp]
theorem steadyStateEnv_replicate (n : ℕ) :
    steadyStateEnv (List.replicate n (false, true)) = FinDist.dirac false := by
  cases n with
  | zero => exact steadyStateEnv_nil
  | succ k =>
    rw [List.replicate_succ']
    exact steadyStateEnv_append_false_true (List.replicate k (false, true))

/-- The stationary policy $\pi_{21} : \{s_0 \mapsto a_2 \mid s_1 \mapsto a_1\}$ from Section 6.2
(line 575), which selects $a_2$ (`true`) in $s_0$ (`false`) and $a_1$ (`false`) in $s_1$ (`true`).
-/
noncomputable def steadyStatePolicy21 : Policy Bool Bool :=
  fun _ s ↦ if s = false then FinDist.dirac true else FinDist.dirac false

/-- Definitional unfolding of `steadyStatePolicy21`. -/
theorem steadyStatePolicy21_def :
    steadyStatePolicy21 =
      fun _ s ↦ if s = false then FinDist.dirac true else FinDist.dirac false := by
  unfold steadyStatePolicy21; rfl

/-- In state $s_0$ (`false`), `steadyStatePolicy21` selects action $a_2$ (`true`). -/
@[simp]
theorem steadyStatePolicy21_false (h : List (Bool × Bool)) :
    steadyStatePolicy21 h false = FinDist.dirac true := by
  simp [steadyStatePolicy21_def]

/-- In state $s_1$ (`true`), `steadyStatePolicy21` selects action $a_1$ (`false`). -/
@[simp]
theorem steadyStatePolicy21_true (h : List (Bool × Bool)) :
    steadyStatePolicy21 h true = FinDist.dirac false := by
  simp [steadyStatePolicy21_def]

/-- The stationary policy $\pi_{22} : \{s_0 \mapsto a_2 \mid s_1 \mapsto a_2\}$ from Section 6.2
(line 575), which selects action $a_2$ (`true`) in every state. -/
noncomputable def steadyStatePolicy22 : Policy Bool Bool := fun _ _ ↦ FinDist.dirac true

/-- Definitional unfolding of `steadyStatePolicy22`. -/
theorem steadyStatePolicy22_def : steadyStatePolicy22 = fun _ _ ↦ FinDist.dirac true := by
  unfold steadyStatePolicy22; rfl

/-- `steadyStatePolicy22` always selects action $a_2$ (`true`). -/
@[simp]
theorem steadyStatePolicy22_apply (h : List (Bool × Bool)) (s : Bool) :
    steadyStatePolicy22 h s = FinDist.dirac true := by
  simp [steadyStatePolicy22_def]

/-- Any policy `π` that selects action $a_2$ (`true`) in state $s_0$ (`false`) induces the
deterministic `n`-step history distribution concentrated on `List.replicate n (false, true)` in
`steadyStateEnv`. -/
theorem inducedHistDist_steadyStateEnv_of_false_eq {π : Policy Bool Bool}
    (hπ : ∀ h, π h false = FinDist.dirac true) (n : ℕ) :
    inducedHistDist steadyStateEnv π n = FinDist.dirac (List.replicate n (false, true)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [inducedHistDist_succ, ih, FinDist.bind_dirac, steadyStateEnv_replicate,
      FinDist.bind_dirac, hπ, FinDist.map_dirac, ← List.replicate_succ']

/-- Under `steadyStatePolicy21`, the `n`-step induced history distribution is concentrated on
`List.replicate n (false, true)`. -/
@[simp]
theorem inducedHistDist_steadyStatePolicy21 (n : ℕ) :
    inducedHistDist steadyStateEnv steadyStatePolicy21 n =
      FinDist.dirac (List.replicate n (false, true)) :=
  inducedHistDist_steadyStateEnv_of_false_eq steadyStatePolicy21_false n

/-- Under `steadyStatePolicy22`, the `n`-step induced history distribution is concentrated on
`List.replicate n (false, true)`. -/
@[simp]
theorem inducedHistDist_steadyStatePolicy22 (n : ℕ) :
    inducedHistDist steadyStateEnv steadyStatePolicy22 n =
      FinDist.dirac (List.replicate n (false, true)) :=
  inducedHistDist_steadyStateEnv_of_false_eq (fun h ↦ steadyStatePolicy22_apply h false) n

/-- In the steady-state environment of Figure 1a, $\pi_{21}$ and $\pi_{22}$ induce identical
`n`-step history distributions $D^{\pi_{21}}_n = D^{\pi_{22}}_n$ at every horizon $n \in
\mathbb{N}$ (Section 6.2, line 583). -/
theorem steadyState_inducedHistDist_eq (n : ℕ) :
    inducedHistDist steadyStateEnv steadyStatePolicy21 n =
      inducedHistDist steadyStateEnv steadyStatePolicy22 n := by
  rw [inducedHistDist_steadyStatePolicy21, inducedHistDist_steadyStatePolicy22]

/-- Under Assumption 2 (`PolicyPrefGoal`), $\pi_{21} \succsim_g \pi_{22}$ and $\pi_{22} \succsim_g
\pi_{21}$ are equivalent for every history preference relation `pref`, and both hold whenever
`pref` is reflexive (e.g. under Completeness). Consequently, any policy ordering that strictly
prefers $\pi_{21}$ to $\pi_{22}$ violates Assumption 2 (Section 6.2, lines 578–583). -/
theorem steadyState_policyPrefGoal_iff
    (pref : FinDist (List (Bool × Bool)) → FinDist (List (Bool × Bool)) → Prop) :
    (PolicyPrefGoal pref steadyStateEnv steadyStatePolicy21 steadyStatePolicy22 ↔
      PolicyPrefGoal pref steadyStateEnv steadyStatePolicy22 steadyStatePolicy21) ∧
    (IsCompletePref pref →
      PolicyPrefGoal pref steadyStateEnv steadyStatePolicy21 steadyStatePolicy22 ∧
        PolicyPrefGoal pref steadyStateEnv steadyStatePolicy22 steadyStatePolicy21) := by
  simp only [policyPrefGoal_iff, steadyState_inducedHistDist_eq]
  refine ⟨trivial, fun hc ↦ ⟨⟨0, fun _ _ ↦ hc.refl _⟩, ⟨0, fun _ _ ↦ hc.refl _⟩⟩⟩

/-- For every Markov reward `r`, discount function `γ`, and horizon `n`, the `n`-step values of
$\pi_{21}$ and $\pi_{22}$ in `steadyStateEnv` are identical. -/
theorem steadyState_nStepValue_eq (r γ : Bool × Bool → ℝ) (n : ℕ) :
    nStepValue steadyStateEnv steadyStatePolicy21 r γ n =
      nStepValue steadyStateEnv steadyStatePolicy22 r γ n := by
  rw [nStepValue_def, nStepValue_def, steadyState_inducedHistDist_eq]

/-- Under Assumption 3 (`PolicyPrefReward`), every Markov reward `r` and discount `γ` assigns weak
preference in both directions between $\pi_{21}$ and $\pi_{22}$, and no Markov reward can make the
value of one policy eventually strictly exceed the other (Section 6.2, line 575). -/
theorem steadyState_no_strict_policyPrefReward (r γ : Bool × Bool → ℝ) :
    PolicyPrefReward steadyStateEnv r γ steadyStatePolicy21 steadyStatePolicy22 ∧
      PolicyPrefReward steadyStateEnv r γ steadyStatePolicy22 steadyStatePolicy21 ∧
      ¬ (∃ N : ℕ, ∀ n ≥ N,
        nStepValue steadyStateEnv steadyStatePolicy21 r γ n <
          nStepValue steadyStateEnv steadyStatePolicy22 r γ n) := by
  simp only [policyPrefReward_iff, steadyState_nStepValue_eq, le_rfl, lt_self_iff_false]
  refine ⟨⟨0, fun _ _ ↦ trivial⟩, ⟨0, fun _ _ ↦ trivial⟩, ?_⟩
  rintro ⟨N, hN⟩
  exact hN N le_rfl

end SteadyState

/-! ### Section 6.2: Entailment Counterexample (Figure 1b) -/

section Entailment

variable {T : Type*}

/-- General prefix preference-reversal impossibility theorem: if `pref` satisfies Transitivity and
Independence (in particular, if `pref` is any vNM preference relation) and there exist
distributions `A, B` and a transition `t` such that $B \succsim A$ (`pref B A`) while $t \cdot A
\succ t \cdot B$ (`StrictPref pref (prependTrans t A) (prependTrans t B)`), then Temporal
$\gamma$-Indifference cannot hold for any nonnegative discount function $\gamma$. -/
theorem not_isTemporalGammaIndifferent_of_pref_reversal
    {pref : FinDist (List T) → FinDist (List T) → Prop}
    (htrans : IsTransitivePref pref) (hind : IsIndependentPref pref)
    {A B : FinDist (List T)} {t : T}
    (hBA : pref B A) (htAB : StrictPref pref (prependTrans t A) (prependTrans t B))
    (γ : T → ℝ) (hγ : ∀ t, 0 ≤ γ t) :
    ¬ IsTemporalGammaIndifferent pref γ hγ := by
  intro htemp
  rw [isTemporalGammaIndifferent_iff] at htemp
  rcases htemp A B t with ⟨_, hInd2⟩
  rw [strictPref_iff] at htAB
  rcases eq_or_lt_of_le (hγ t) with hγ0 | hγ_pos
  · have hp1 : 1 / (γ t + 1) = 1 := by rw [← hγ0, zero_add, div_one]
    have hM1 :
        FinDist.mix (1 / (γ t + 1)) (inv_add_one_nonneg (hγ t))
          (inv_add_one_le_one (hγ t)) (prependTrans t A) B = prependTrans t A := by
      ext x
      simp [hp1]
    have hM2 :
        FinDist.mix (1 / (γ t + 1)) (inv_add_one_nonneg (hγ t))
          (inv_add_one_le_one (hγ t)) (prependTrans t B) A = prependTrans t B := by
      ext x
      simp [hp1]
    rw [hM1, hM2] at hInd2
    exact htAB.2 hInd2
  · have hp0 : 0 < 1 / (γ t + 1) := div_pos one_pos (by linarith)
    have hp1 : 1 / (γ t + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hq0 : 0 < 1 - 1 / (γ t + 1) := sub_pos.mpr hp1
    have hq1 : 1 - 1 / (γ t + 1) < 1 := sub_lt_self 1 hp0
    dsimp only [IsIndependentPref] at hind
    rw [GameTheory.isIndependentPref_iff] at hind
    have hnot_M2_M1 :
        ¬ pref
          (FinDist.mix (1 / (γ t + 1)) hp0.le hp1.le (prependTrans t B) B)
          (FinDist.mix (1 / (γ t + 1)) hp0.le hp1.le (prependTrans t A) B) := by
      intro hcontra
      exact htAB.2 ((hind (prependTrans t B) (prependTrans t A) B _ hp0 hp1).mpr hcontra)
    have hM2_M3 :
        pref
          (FinDist.mix (1 / (γ t + 1)) hp0.le hp1.le (prependTrans t B) B)
          (FinDist.mix (1 / (γ t + 1)) hp0.le hp1.le (prependTrans t B) A) := by
      have h1 := (hind B A (prependTrans t B) (1 - 1 / (γ t + 1)) hq0 hq1).mp hBA
      change pref
        (FinDist.mix (1 - 1 / (γ t + 1)) hq0.le hq1.le B (prependTrans t B))
        (FinDist.mix (1 - 1 / (γ t + 1)) hq0.le hq1.le A (prependTrans t B)) at h1
      rwa [← FinDist.mix_comm (1 / (γ t + 1)) hp0.le hp1.le (prependTrans t B) B,
        ← FinDist.mix_comm (1 / (γ t + 1)) hp0.le hp1.le (prependTrans t B) A] at h1
    rw [isTransitivePref_iff] at htrans
    exact hnot_M2_M1 (htrans _ _ _ hM2_M3 hInd2)

/-- Two-prefix entailment impossibility theorem: if `pref` satisfies Completeness, Transitivity,
and Independence, and there exist continuations `A, B` and two initial transitions `t₁, t₂` such
that $t_1 \cdot A \succ t_1 \cdot B$ and $t_2 \cdot B \succ t_2 \cdot A$ (opposing optimal
continuation choices after $t_1$ versus $t_2$, as in Figure 1b), then `pref` violates Temporal
$\gamma$-Indifference for every nonnegative discount function $\gamma$. -/
theorem entailment_two_prefix_no_temporal_gamma_indifferent
    {pref : FinDist (List T) → FinDist (List T) → Prop}
    (hcomp : IsCompletePref pref) (htrans : IsTransitivePref pref) (hind : IsIndependentPref pref)
    {A B : FinDist (List T)} {t₁ t₂ : T}
    (ht₁ : StrictPref pref (prependTrans t₁ A) (prependTrans t₁ B))
    (ht₂ : StrictPref pref (prependTrans t₂ B) (prependTrans t₂ A))
    (γ : T → ℝ) (hγ : ∀ t, 0 ≤ γ t) :
    ¬ IsTemporalGammaIndifferent pref γ hγ := by
  rw [isCompletePref_iff] at hcomp
  rcases hcomp B A with hBA | hAB
  · exact not_isTemporalGammaIndifferent_of_pref_reversal htrans hind hBA ht₁ γ hγ
  · exact not_isTemporalGammaIndifferent_of_pref_reversal htrans hind hAB ht₂ γ hγ

/-- Single-prefix formalization note companion lemma (Section 6.2, line 588): for an
expected-utility preference `expectPref u`, if a single pair `(A, B)` and transition `t` satisfy
$\mathbf{E}[u(t \cdot A)] - \mathbf{E}[u(t \cdot B)] = \mathbf{E}[u(A)] - \mathbf{E}[u(B)]$, then
choosing $\gamma(t) = 1$ makes the two mixtures in Temporal $\gamma$-Indifference indifferent for
that pair `(A, B)` and transition `t`. -/
theorem entailment_single_prefix_gamma_one_indiff (u : List T → ℝ)
    (A B : FinDist (List T)) (t : T)
    (hdiff : FinDist.expect u (prependTrans t A) - FinDist.expect u (prependTrans t B) =
      FinDist.expect u A - FinDist.expect u B) :
    Indiff (expectPref u)
      (FinDist.mix (1 / ((1 : ℝ) + 1)) (inv_add_one_nonneg zero_le_one)
        (inv_add_one_le_one zero_le_one) (prependTrans t A) B)
      (FinDist.mix (1 / ((1 : ℝ) + 1)) (inv_add_one_nonneg zero_le_one)
        (inv_add_one_le_one zero_le_one) (prependTrans t B) A) := by
  rw [indiff_expectPref_iff, FinDist.expect_mix, FinDist.expect_mix]
  linarith

/-- Continuation distribution $A = \mathrm{dirac}\,[(s_1, a_2)]$ from Section 6.2 (line 588). -/
noncomputable def entailmentDistA : FinDist (List (Bool × Bool)) := FinDist.dirac [(true, true)]

/-- Definitional unfolding of `entailmentDistA`. -/
theorem entailmentDistA_def : entailmentDistA = FinDist.dirac [(true, true)] := by
  unfold entailmentDistA; rfl

/-- Continuation distribution $B = \mathrm{dirac}\,[(s_1, a_1)]$ from Section 6.2 (line 588). -/
noncomputable def entailmentDistB : FinDist (List (Bool × Bool)) := FinDist.dirac [(true, false)]

/-- Definitional unfolding of `entailmentDistB`. -/
theorem entailmentDistB_def : entailmentDistB = FinDist.dirac [(true, false)] := by
  unfold entailmentDistB; rfl

/-- Initial transition $t_1 = (s_0, a_1) = (\mathrm{false}, \mathrm{false})$ (Section 6.2). -/
def entailmentTrans1 : Bool × Bool := (false, false)

/-- Definitional unfolding of `entailmentTrans1`. -/
theorem entailmentTrans1_def : entailmentTrans1 = (false, false) := by
  unfold entailmentTrans1; rfl

/-- Complementary initial transition $t_2 = (s_0, a_2) = (\mathrm{false}, \mathrm{true})$. -/
def entailmentTrans2 : Bool × Bool := (false, true)

/-- Definitional unfolding of `entailmentTrans2`. -/
theorem entailmentTrans2_def : entailmentTrans2 = (false, true) := by
  unfold entailmentTrans2; rfl

/-- Concrete trajectory utility function for the Figure 1b entailment counterexample: assigns
utility `1` to two-step histories that take opposing actions across states $s_0$ (`false`) and
$s_1$ (`true`), namely $[(s_0, a_1), (s_1, a_2)]$ and $[(s_0, a_2), (s_1, a_1)]$, and `0` to all
other histories. -/
def entailmentUtility : List (Bool × Bool) → ℝ
  | [(false, false), (true, true)] => 1
  | [(false, true), (true, false)] => 1
  | _ => 0

/-- Definitional unfolding of `entailmentUtility`. -/
theorem entailmentUtility_def (h : List (Bool × Bool)) :
    entailmentUtility h =
      match h with
      | [(false, false), (true, true)] => 1
      | [(false, true), (true, false)] => 1
      | _ => 0 := by
  unfold entailmentUtility; rfl

/-- The entailment preference relation induced by `entailmentUtility`. -/
def entailmentPref : FinDist (List (Bool × Bool)) → FinDist (List (Bool × Bool)) → Prop :=
  expectPref entailmentUtility

/-- Definitional unfolding of `entailmentPref`. -/
theorem entailmentPref_def : entailmentPref = expectPref entailmentUtility := by
  unfold entailmentPref; rfl

/-- The entailment preference relation satisfies all four vNM rationality axioms. -/
theorem isVNMPreference_entailmentPref : IsVNMPreference entailmentPref := by
  rw [entailmentPref_def]
  exact isVNMPreference_expectPref entailmentUtility

/-- Under `entailmentPref`, $t_1 \cdot A = [(s_0, a_1), (s_1, a_2)]$ is strictly preferred to $t_1
\cdot B = [(s_0, a_1), (s_1, a_1)]$ (Section 6.2, line 588). -/
theorem entailmentPref_strictPref_trans1 :
    StrictPref entailmentPref
      (prependTrans entailmentTrans1 entailmentDistA)
      (prependTrans entailmentTrans1 entailmentDistB) := by
  rw [entailmentPref_def, strictPref_expectPref_iff, entailmentDistA_def, entailmentDistB_def,
    entailmentTrans1_def, prependTrans_dirac, prependTrans_dirac, FinDist.expect_dirac,
    FinDist.expect_dirac, entailmentUtility_def, entailmentUtility_def]
  norm_num

/-- Under `entailmentPref`, $t_2 \cdot B = [(s_0, a_2), (s_1, a_1)]$ is strictly preferred to $t_2
\cdot A = [(s_0, a_2), (s_1, a_2)]$ (Section 6.2, line 588). -/
theorem entailmentPref_strictPref_trans2 :
    StrictPref entailmentPref
      (prependTrans entailmentTrans2 entailmentDistB)
      (prependTrans entailmentTrans2 entailmentDistA) := by
  rw [entailmentPref_def, strictPref_expectPref_iff, entailmentDistA_def, entailmentDistB_def,
    entailmentTrans2_def, prependTrans_dirac, prependTrans_dirac, FinDist.expect_dirac,
    FinDist.expect_dirac, entailmentUtility_def, entailmentUtility_def]
  norm_num

/-- The Figure 1b entailment preference relation `entailmentPref` violates Temporal
$\gamma$-Indifference (Axiom 5) for every nonnegative discount function $\gamma$ (Section 6.2,
line 588). -/
theorem not_isTemporalGammaIndifferent_entailmentPref
    (γ : Bool × Bool → ℝ) (hγ : ∀ t, 0 ≤ γ t) :
    ¬ IsTemporalGammaIndifferent entailmentPref γ hγ := by
  rw [entailmentPref_def]
  exact entailment_two_prefix_no_temporal_gamma_indifferent
    (isCompletePref_expectPref entailmentUtility)
    (isTransitivePref_expectPref entailmentUtility)
    (isIndependentPref_expectPref entailmentUtility)
    entailmentPref_strictPref_trans1
    entailmentPref_strictPref_trans2
    γ hγ

/-- The two-state, two-action oscillating environment from Figure 1b
(`figures/soap_inexpress.pdf`). Starting in state $s_0$ (`false`), every transition from $s_0$
moves deterministically to $s_1$ (`true`), and every transition from $s_1$ moves deterministically
back to $s_0$ (`false`). -/
noncomputable def entailmentEnv (h : List (Bool × Bool)) : FinDist Bool :=
  match h.reverse with
  | [] => FinDist.dirac false
  | (false, _) :: _ => FinDist.dirac true
  | (true, _) :: _ => FinDist.dirac false

/-- Definitional unfolding of `entailmentEnv`. -/
theorem entailmentEnv_def (h : List (Bool × Bool)) :
    entailmentEnv h =
      match h.reverse with
      | [] => FinDist.dirac false
      | (false, _) :: _ => FinDist.dirac true
      | (true, _) :: _ => FinDist.dirac false := by
  unfold entailmentEnv; rfl

/-- At the empty history, `entailmentEnv` starts deterministically in state $s_0$ (`false`). -/
@[simp]
theorem entailmentEnv_nil : entailmentEnv [] = FinDist.dirac false := by
  rw [entailmentEnv_def]; rfl

/-- After any history ending in a transition from $s_0$ (`false`), `entailmentEnv` transitions
deterministically to $s_1$ (`true`). -/
@[simp]
theorem entailmentEnv_append_false (h : List (Bool × Bool)) (a : Bool) :
    entailmentEnv (h ++ [(false, a)]) = FinDist.dirac true := by
  simp [entailmentEnv_def]

/-- After any history ending in a transition from $s_1$ (`true`), `entailmentEnv` transitions
deterministically to $s_0$ (`false`). -/
@[simp]
theorem entailmentEnv_append_true (h : List (Bool × Bool)) (a : Bool) :
    entailmentEnv (h ++ [(true, a)]) = FinDist.dirac false := by
  simp [entailmentEnv_def]

/-- Stationary policy $\pi_{12} : \{s_0 \mapsto a_1 \mid s_1 \mapsto a_2\}$ from Figure 1b. -/
noncomputable def entailmentPolicy12 : Policy Bool Bool :=
  fun _ s ↦ if s = false then FinDist.dirac false else FinDist.dirac true

/-- Definitional unfolding of `entailmentPolicy12`. -/
theorem entailmentPolicy12_def :
    entailmentPolicy12 =
      fun _ s ↦ if s = false then FinDist.dirac false else FinDist.dirac true := by
  unfold entailmentPolicy12; rfl

/-- In state $s_0$ (`false`), `entailmentPolicy12` selects $a_1$ (`false`). -/
@[simp]
theorem entailmentPolicy12_false (h : List (Bool × Bool)) :
    entailmentPolicy12 h false = FinDist.dirac false := by
  simp [entailmentPolicy12_def]

/-- In state $s_1$ (`true`), `entailmentPolicy12` selects $a_2$ (`true`). -/
@[simp]
theorem entailmentPolicy12_true (h : List (Bool × Bool)) :
    entailmentPolicy12 h true = FinDist.dirac true := by
  simp [entailmentPolicy12_def]

/-- Stationary policy $\pi_{21} : \{s_0 \mapsto a_2 \mid s_1 \mapsto a_1\}$ from Figure 1b. -/
noncomputable def entailmentPolicy21 : Policy Bool Bool :=
  fun _ s ↦ if s = false then FinDist.dirac true else FinDist.dirac false

/-- Definitional unfolding of `entailmentPolicy21`. -/
theorem entailmentPolicy21_def :
    entailmentPolicy21 =
      fun _ s ↦ if s = false then FinDist.dirac true else FinDist.dirac false := by
  unfold entailmentPolicy21; rfl

/-- In state $s_0$ (`false`), `entailmentPolicy21` selects $a_2$ (`true`). -/
@[simp]
theorem entailmentPolicy21_false (h : List (Bool × Bool)) :
    entailmentPolicy21 h false = FinDist.dirac true := by
  simp [entailmentPolicy21_def]

/-- In state $s_1$ (`true`), `entailmentPolicy21` selects $a_1$ (`false`). -/
@[simp]
theorem entailmentPolicy21_true (h : List (Bool × Bool)) :
    entailmentPolicy21 h true = FinDist.dirac false := by
  simp [entailmentPolicy21_def]

/-- Stationary policy $\pi_{11} : \{s_0 \mapsto a_1 \mid s_1 \mapsto a_1\}$ selecting $a_1$
(`false`) in both states. -/
noncomputable def entailmentPolicy11 : Policy Bool Bool := fun _ _ ↦ FinDist.dirac false

/-- Definitional unfolding of `entailmentPolicy11`. -/
theorem entailmentPolicy11_def : entailmentPolicy11 = fun _ _ ↦ FinDist.dirac false := by
  unfold entailmentPolicy11; rfl

/-- `entailmentPolicy11` always selects action $a_1$ (`false`). -/
@[simp]
theorem entailmentPolicy11_apply (h : List (Bool × Bool)) (s : Bool) :
    entailmentPolicy11 h s = FinDist.dirac false := by
  simp [entailmentPolicy11_def]

/-- Stationary policy $\pi_{22} : \{s_0 \mapsto a_2 \mid s_1 \mapsto a_2\}$ selecting $a_2$ (`true`)
in both states. -/
noncomputable def entailmentPolicy22 : Policy Bool Bool := fun _ _ ↦ FinDist.dirac true

/-- Definitional unfolding of `entailmentPolicy22`. -/
theorem entailmentPolicy22_def : entailmentPolicy22 = fun _ _ ↦ FinDist.dirac true := by
  unfold entailmentPolicy22; rfl

/-- `entailmentPolicy22` always selects action $a_2$ (`true`). -/
@[simp]
theorem entailmentPolicy22_apply (h : List (Bool × Bool)) (s : Bool) :
    entailmentPolicy22 h s = FinDist.dirac true := by
  simp [entailmentPolicy22_def]

private lemma inducedHistDist_entailmentEnv_two {π : Policy Bool Bool} {a₀ a₁ : Bool}
    (h0 : π [] false = FinDist.dirac a₀)
    (h1 : π [(false, a₀)] true = FinDist.dirac a₁) :
    inducedHistDist entailmentEnv π 2 = FinDist.dirac [(false, a₀), (true, a₁)] := by
  have hstep1 : inducedHistDist entailmentEnv π 1 = FinDist.dirac [(false, a₀)] := by
    rw [inducedHistDist_succ, inducedHistDist_zero, FinDist.bind_dirac, entailmentEnv_nil,
      FinDist.bind_dirac, h0, FinDist.map_dirac]
    rfl
  have hsingle : entailmentEnv [(false, a₀)] = FinDist.dirac true := by
    simpa using entailmentEnv_append_false [] a₀
  rw [inducedHistDist_succ, hstep1, FinDist.bind_dirac, hsingle, FinDist.bind_dirac, h1,
    FinDist.map_dirac]
  rfl

/-- Two-step induced history distributions of the four stationary policies $\pi_{12}, \pi_{21},
\pi_{11}, \pi_{22}$ in the Figure 1b environment `entailmentEnv`. -/
theorem entailmentEnv_inducedHistDist_two :
    inducedHistDist entailmentEnv entailmentPolicy12 2 =
        prependTrans entailmentTrans1 entailmentDistA ∧
      inducedHistDist entailmentEnv entailmentPolicy21 2 =
        prependTrans entailmentTrans2 entailmentDistB ∧
      inducedHistDist entailmentEnv entailmentPolicy11 2 =
        prependTrans entailmentTrans1 entailmentDistB ∧
      inducedHistDist entailmentEnv entailmentPolicy22 2 =
        prependTrans entailmentTrans2 entailmentDistA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inducedHistDist_entailmentEnv_two (entailmentPolicy12_false [])
      (entailmentPolicy12_true _), entailmentTrans1_def, entailmentDistA_def, prependTrans_dirac]
  · rw [inducedHistDist_entailmentEnv_two (entailmentPolicy21_false [])
      (entailmentPolicy21_true _), entailmentTrans2_def, entailmentDistB_def, prependTrans_dirac]
  · rw [inducedHistDist_entailmentEnv_two (entailmentPolicy11_apply [] false)
      (entailmentPolicy11_apply _ true), entailmentTrans1_def, entailmentDistB_def,
      prependTrans_dirac]
  · rw [inducedHistDist_entailmentEnv_two (entailmentPolicy22_apply [] false)
      (entailmentPolicy22_apply _ true), entailmentTrans2_def, entailmentDistA_def,
      prependTrans_dirac]

/-- In `entailmentEnv`, the opposing-action stationary policies $\pi_{12}$ and $\pi_{21}$ are
strictly preferred under `entailmentPref` at horizon 2 to the constant-action policies $\pi_{11}$
and $\pi_{22}$, respectively (Figure 1b, Section 6.2, line 588). -/
theorem entailmentEnv_opposing_policies_preferred :
    StrictPref entailmentPref
        (inducedHistDist entailmentEnv entailmentPolicy12 2)
        (inducedHistDist entailmentEnv entailmentPolicy11 2) ∧
      StrictPref entailmentPref
        (inducedHistDist entailmentEnv entailmentPolicy21 2)
        (inducedHistDist entailmentEnv entailmentPolicy22 2) := by
  obtain ⟨h12, h21, h11, h22⟩ := entailmentEnv_inducedHistDist_two
  rw [h12, h11, h21, h22]
  exact ⟨entailmentPref_strictPref_trans1, entailmentPref_strictPref_trans2⟩

end Entailment

/-! ### Section 7.2: Multiple Objectives — Constrained MDPs (Figure 2) -/

section ConstrainedMDP

/-- Two-step history $LL = [\mathrm{false}, \mathrm{false}]$ from Figure 2 (`figures/cmdp.pdf`). -/
def cmdpHistLL : List Bool := [false, false]

/-- Definitional unfolding of `cmdpHistLL`. -/
theorem cmdpHistLL_def : cmdpHistLL = [false, false] := by
  unfold cmdpHistLL; rfl

/-- Two-step history $LR = [\mathrm{false}, \mathrm{true}]$ from Figure 2 (`figures/cmdp.pdf`). -/
def cmdpHistLR : List Bool := [false, true]

/-- Definitional unfolding of `cmdpHistLR`. -/
theorem cmdpHistLR_def : cmdpHistLR = [false, true] := by
  unfold cmdpHistLR; rfl

/-- Two-step history $RL = [\mathrm{true}, \mathrm{false}]$ from Figure 2 (`figures/cmdp.pdf`). -/
def cmdpHistRL : List Bool := [true, false]

/-- Definitional unfolding of `cmdpHistRL`. -/
theorem cmdpHistRL_def : cmdpHistRL = [true, false] := by
  unfold cmdpHistRL; rfl

/-- Two-step history $RR = [\mathrm{true}, \mathrm{true}]$ from Figure 2 (`figures/cmdp.pdf`). -/
def cmdpHistRR : List Bool := [true, true]

/-- Definitional unfolding of `cmdpHistRR`. -/
theorem cmdpHistRR_def : cmdpHistRR = [true, true] := by
  unfold cmdpHistRR; rfl

/-- Base cumulative reward $r_1$ from Figure 2 (`figures/cmdp.pdf`): $r_1(LL) = 1$, $r_1(LR) = 0$,
$r_1(RL) = 1$, $r_1(RR) = 0$. -/
def cmdpReward1 : List Bool → ℝ
  | [false, false] => 1 | [false, true] => 0 | [true, false] => 1 | [true, true] => 0 | _ => 0

/-- Definitional unfolding of `cmdpReward1`. -/
theorem cmdpReward1_def (h : List Bool) :
    cmdpReward1 h = match h with
      | [false, false] => 1 | [false, true] => 0 | [true, false] => 1 | [true, true] => 0
      | _ => 0 := by
  unfold cmdpReward1; rfl

/-- Secondary constraint cumulative reward $r_2$ from Figure 2 (`figures/cmdp.pdf`): $r_2(LL) =
-1$, $r_2(LR) = -1$, $r_2(RL) = -1$, $r_2(RR) = 1$. -/
def cmdpReward2 : List Bool → ℝ
  | [false, false] => -1 | [false, true] => -1 | [true, false] => -1 | [true, true] => 1 | _ => 0

/-- Definitional unfolding of `cmdpReward2`. -/
theorem cmdpReward2_def (h : List Bool) :
    cmdpReward2 h = match h with
      | [false, false] => -1 | [false, true] => -1 | [true, false] => -1 | [true, true] => 1
      | _ => 0 := by
  unfold cmdpReward2; rfl

/-- A distribution over histories in the Figure 2 Constrained MDP is feasible iff its expected
value under the secondary reward $r_2$ is nonnegative (Section 7.2, line 666). -/
def cmdpFeasible (D : FinDist (List Bool)) : Prop := 0 ≤ FinDist.expect cmdpReward2 D

/-- Definitional unfolding of `cmdpFeasible`. -/
theorem cmdpFeasible_def (D : FinDist (List Bool)) :
    cmdpFeasible D = (0 ≤ FinDist.expect cmdpReward2 D) := by
  unfold cmdpFeasible; rfl

/-- Characterization of `cmdpFeasible`. -/
@[simp, grind =]
theorem cmdpFeasible_iff (D : FinDist (List Bool)) :
    cmdpFeasible D ↔ 0 ≤ FinDist.expect cmdpReward2 D := by
  rw [cmdpFeasible_def]

/-- Constrained MDP preference relation from Section 7.2 (lines 666–667): feasible distributions
are strictly preferred to infeasible distributions, feasible distributions are ordered by their
expected utility under the base reward $r_1$, and infeasible distributions are mutually
indifferent. -/
def cmdpPref (A B : FinDist (List Bool)) : Prop :=
  (cmdpFeasible A ∧ ¬ cmdpFeasible B) ∨
    (cmdpFeasible A ∧ cmdpFeasible B ∧
      FinDist.expect cmdpReward1 B ≤ FinDist.expect cmdpReward1 A) ∨
    (¬ cmdpFeasible A ∧ ¬ cmdpFeasible B)

/-- Definitional unfolding of `cmdpPref`. -/
theorem cmdpPref_def (A B : FinDist (List Bool)) :
    cmdpPref A B =
      ((cmdpFeasible A ∧ ¬ cmdpFeasible B) ∨
        (cmdpFeasible A ∧ cmdpFeasible B ∧
          FinDist.expect cmdpReward1 B ≤ FinDist.expect cmdpReward1 A) ∨
        (¬ cmdpFeasible A ∧ ¬ cmdpFeasible B)) := by
  unfold cmdpPref; rfl

/-- Characterization of `cmdpPref`. -/
@[simp, grind =]
theorem cmdpPref_iff (A B : FinDist (List Bool)) :
    cmdpPref A B ↔
      (cmdpFeasible A ∧ ¬ cmdpFeasible B) ∨
        (cmdpFeasible A ∧ cmdpFeasible B ∧
          FinDist.expect cmdpReward1 B ≤ FinDist.expect cmdpReward1 A) ∨
        (¬ cmdpFeasible A ∧ ¬ cmdpFeasible B) := by
  rw [cmdpPref_def]

/-- `cmdpPref` satisfies Completeness (Axiom 1). -/
theorem isCompletePref_cmdpPref : IsCompletePref cmdpPref := by
  rw [isCompletePref_iff]
  intro A B
  simp only [cmdpPref_iff]
  by_cases hA : cmdpFeasible A <;> by_cases hB : cmdpFeasible B
  · rcases le_total (FinDist.expect cmdpReward1 B) (FinDist.expect cmdpReward1 A) with hle | hle
    · exact Or.inl (Or.inr (Or.inl ⟨hA, hB, hle⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hB, hA, hle⟩))
  · exact Or.inl (Or.inl ⟨hA, hB⟩)
  · exact Or.inr (Or.inl ⟨hB, hA⟩)
  · exact Or.inl (Or.inr (Or.inr ⟨hA, hB⟩))

/-- `cmdpPref` satisfies Transitivity (Axiom 2). -/
theorem isTransitivePref_cmdpPref : IsTransitivePref cmdpPref := by
  rw [isTransitivePref_iff]
  intro A B C hAB hBC
  simp only [cmdpPref_iff] at hAB hBC ⊢
  rcases hAB with ⟨hA, hnB⟩ | ⟨hA, hB, hle1⟩ | ⟨hnA, hnB⟩
  · rcases hBC with ⟨hB, _⟩ | ⟨hB, _, _⟩ | ⟨_, hnC⟩
    · exact absurd hB hnB
    · exact absurd hB hnB
    · exact Or.inl ⟨hA, hnC⟩
  · rcases hBC with ⟨_, hnC⟩ | ⟨_, hC, hle2⟩ | ⟨hnB, _⟩
    · exact Or.inl ⟨hA, hnC⟩
    · exact Or.inr (Or.inl ⟨hA, hC, le_trans hle2 hle1⟩)
    · exact absurd hB hnB
  · rcases hBC with ⟨hB, _⟩ | ⟨hB, _, _⟩ | ⟨_, hnC⟩
    · exact absurd hB hnB
    · exact absurd hB hnB
    · exact Or.inr (Or.inr ⟨hnA, hnC⟩)

/-- Distribution $A = \frac{1}{2} RL + \frac{1}{2} RR$ from Section 7.2 (lines 668 and 676). -/
noncomputable def cmdpDistA : FinDist (List Bool) :=
  FinDist.mix (1 / 2) (by norm_num) (by norm_num)
    (FinDist.dirac cmdpHistRL) (FinDist.dirac cmdpHistRR)

/-- Definitional unfolding of `cmdpDistA`. -/
theorem cmdpDistA_def :
    cmdpDistA =
      FinDist.mix (1 / 2) (by norm_num) (by norm_num)
        (FinDist.dirac cmdpHistRL) (FinDist.dirac cmdpHistRR) := by
  unfold cmdpDistA; rfl

/-- Distribution $B = LL$ used in the Constrained MDP Independence counterexample. -/
noncomputable def cmdpDistB : FinDist (List Bool) := FinDist.dirac cmdpHistLL

/-- Definitional unfolding of `cmdpDistB`. -/
theorem cmdpDistB_def : cmdpDistB = FinDist.dirac cmdpHistLL := by
  unfold cmdpDistB; rfl

/-- Distribution $C = RR$ used in the Constrained MDP Independence counterexample. -/
noncomputable def cmdpDistC : FinDist (List Bool) := FinDist.dirac cmdpHistRR

/-- Definitional unfolding of `cmdpDistC`. -/
theorem cmdpDistC_def : cmdpDistC = FinDist.dirac cmdpHistRR := by
  unfold cmdpDistC; rfl

/-- Distribution $B_{\mathrm{cont}} = \frac{1}{2} LR + \frac{1}{2} RR$ used in the Constrained MDP
Continuity counterexample (Section 7.2, line 676). -/
noncomputable def cmdpDistBCont : FinDist (List Bool) :=
  FinDist.mix (1 / 2) (by norm_num) (by norm_num)
    (FinDist.dirac cmdpHistLR) (FinDist.dirac cmdpHistRR)

/-- Definitional unfolding of `cmdpDistBCont`. -/
theorem cmdpDistBCont_def :
    cmdpDistBCont =
      FinDist.mix (1 / 2) (by norm_num) (by norm_num)
        (FinDist.dirac cmdpHistLR) (FinDist.dirac cmdpHistRR) := by
  unfold cmdpDistBCont; rfl

/-- Expected rewards of `cmdpDistA`: $\mathbf{E}_A[r_1] = 1/2$ and $\mathbf{E}_A[r_2] = 0$. -/
theorem expect_cmdpDistA :
    FinDist.expect cmdpReward1 cmdpDistA = 1 / 2 ∧
      FinDist.expect cmdpReward2 cmdpDistA = 0 := by
  rw [cmdpDistA_def, cmdpHistRL_def, cmdpHistRR_def]
  simp only [FinDist.expect_mix, FinDist.expect_dirac, cmdpReward1_def, cmdpReward2_def]
  norm_num

/-- `cmdpDistA` is feasible ($\mathbf{E}_A[r_2] = 0 \ge 0$). -/
theorem cmdpFeasible_cmdpDistA : cmdpFeasible cmdpDistA := by
  rw [cmdpFeasible_iff, expect_cmdpDistA.2]

/-- Expected rewards of `cmdpDistB`: $\mathbf{E}_B[r_1] = 1$ and $\mathbf{E}_B[r_2] = -1$. -/
theorem expect_cmdpDistB :
    FinDist.expect cmdpReward1 cmdpDistB = 1 ∧
      FinDist.expect cmdpReward2 cmdpDistB = -1 := by
  rw [cmdpDistB_def, cmdpHistLL_def]
  simp only [FinDist.expect_dirac, cmdpReward1_def, cmdpReward2_def]
  norm_num

/-- `cmdpDistB = LL` is infeasible ($\mathbf{E}_B[r_2] = -1 < 0$). -/
theorem not_cmdpFeasible_cmdpDistB : ¬ cmdpFeasible cmdpDistB := by
  rw [cmdpFeasible_iff, expect_cmdpDistB.2]
  norm_num

/-- Expected rewards of `cmdpDistC = RR`: $\mathbf{E}_C[r_1] = 0$ and $\mathbf{E}_C[r_2] = 1$. -/
theorem expect_cmdpDistC :
    FinDist.expect cmdpReward1 cmdpDistC = 0 ∧
      FinDist.expect cmdpReward2 cmdpDistC = 1 := by
  rw [cmdpDistC_def, cmdpHistRR_def]
  simp only [FinDist.expect_dirac, cmdpReward1_def, cmdpReward2_def]
  norm_num

/-- `cmdpDistC = RR` is feasible ($\mathbf{E}_C[r_2] = 1 \ge 0$). -/
theorem cmdpFeasible_cmdpDistC : cmdpFeasible cmdpDistC := by
  rw [cmdpFeasible_iff, expect_cmdpDistC.2]
  norm_num

/-- Expected rewards of `cmdpDistBCont`: $\mathbf{E}[r_1] = 0$ and $\mathbf{E}[r_2] = 0$. -/
theorem expect_cmdpDistBCont :
    FinDist.expect cmdpReward1 cmdpDistBCont = 0 ∧
      FinDist.expect cmdpReward2 cmdpDistBCont = 0 := by
  rw [cmdpDistBCont_def, cmdpHistLR_def, cmdpHistRR_def]
  simp only [FinDist.expect_mix, FinDist.expect_dirac, cmdpReward1_def, cmdpReward2_def]
  norm_num

/-- `cmdpDistBCont` is feasible ($\mathbf{E}[r_2] = 0 \ge 0$). -/
theorem cmdpFeasible_cmdpDistBCont : cmdpFeasible cmdpDistBCont := by
  rw [cmdpFeasible_iff, expect_cmdpDistBCont.2]

/-- In Figure 2, $A = \frac{1}{2} RL + \frac{1}{2} RR$ is strictly preferred to $B = LL$ because
$A$ is feasible and $B$ is infeasible (Section 7.2, line 669). -/
theorem cmdpPref_strictPref_A_B : StrictPref cmdpPref cmdpDistA cmdpDistB := by
  rw [strictPref_iff, cmdpPref_iff, cmdpPref_iff]
  refine ⟨Or.inl ⟨cmdpFeasible_cmdpDistA, not_cmdpFeasible_cmdpDistB⟩, ?_⟩
  rintro (⟨hB, _⟩ | ⟨hB, _, _⟩ | ⟨_, hnA⟩)
  · exact not_cmdpFeasible_cmdpDistB hB
  · exact not_cmdpFeasible_cmdpDistB hB
  · exact hnA cmdpFeasible_cmdpDistA

/-- When $A$ and $B$ are equally mixed with $C = RR$, the preference reverses: $\frac{1}{2} B +
\frac{1}{2} C \succ \frac{1}{2} A + \frac{1}{2} C$, because both mixtures are feasible
($\mathbf{E}[r_2] = 0$ and $\mathbf{E}[r_2] = 1/2$) while $\mathbf{E}_{\frac{1}{2}B +
\frac{1}{2}C}[r_1] = 1/2 > 1/4 = \mathbf{E}_{\frac{1}{2}A + \frac{1}{2}C}[r_1]$ (Section 7.2,
lines 671–673). -/
theorem cmdpPref_strictPref_mix_B_C_mix_A_C :
    StrictPref cmdpPref
      (FinDist.mix (1 / 2) (by norm_num) (by norm_num) cmdpDistB cmdpDistC)
      (FinDist.mix (1 / 2) (by norm_num) (by norm_num) cmdpDistA cmdpDistC) := by
  have hfeasBC :
      cmdpFeasible (FinDist.mix (1 / 2) (by norm_num) (by norm_num) cmdpDistB cmdpDistC) := by
    rw [cmdpFeasible_iff, FinDist.expect_mix, expect_cmdpDistB.2, expect_cmdpDistC.2]
    norm_num
  have hfeasAC :
      cmdpFeasible (FinDist.mix (1 / 2) (by norm_num) (by norm_num) cmdpDistA cmdpDistC) := by
    rw [cmdpFeasible_iff, FinDist.expect_mix, expect_cmdpDistA.2, expect_cmdpDistC.2]
    norm_num
  have hr1BC :
      FinDist.expect cmdpReward1
        (FinDist.mix (1 / 2) (by norm_num) (by norm_num) cmdpDistB cmdpDistC) = 1 / 2 := by
    rw [FinDist.expect_mix, expect_cmdpDistB.1, expect_cmdpDistC.1]
    norm_num
  have hr1AC :
      FinDist.expect cmdpReward1
        (FinDist.mix (1 / 2) (by norm_num) (by norm_num) cmdpDistA cmdpDistC) = 1 / 4 := by
    rw [FinDist.expect_mix, expect_cmdpDistA.1, expect_cmdpDistC.1]
    norm_num
  rw [strictPref_iff, cmdpPref_iff, cmdpPref_iff]
  refine ⟨Or.inr (Or.inl ⟨hfeasBC, hfeasAC, by linarith⟩), ?_⟩
  rintro (⟨_, hnBC⟩ | ⟨_, _, hle⟩ | ⟨hnAC, _⟩)
  · exact hnBC hfeasBC
  · linarith
  · exact hnAC hfeasAC

/-- Constrained MDP preferences in Figure 2 violate the vNM Independence axiom (Section 7.2, lines
668–673). -/
theorem not_isIndependentPref_cmdpPref : ¬ IsIndependentPref cmdpPref := by
  dsimp only [IsIndependentPref]
  rw [GameTheory.isIndependentPref_iff]
  intro hind
  have hAB := (Order.strictPart_iff.mp cmdpPref_strictPref_A_B).1
  have hmix := (hind cmdpDistA cmdpDistB cmdpDistC (1 / 2) (by norm_num) (by norm_num)).mp hAB
  exact (Order.strictPart_iff.mp cmdpPref_strictPref_mix_B_C_mix_A_C).2 hmix

/-- Literal Figure 2 / line 676 continuity discrepancy: for the literal choice $C = RR$ written in
line 676, $C = RR$ is actually feasible ($\mathbf{E}_{RR}[r_2] = 1 \ge 0$) and indifferent to $B =
\frac{1}{2} LR + \frac{1}{2} RR$ (both are feasible with $\mathbf{E}[r_1] = 0$), so $p = 0$
satisfies $p A + (1 - p) C \sim B$. -/
theorem cmdp_continuity_literal_C_RR_is_feasible :
    cmdpFeasible cmdpDistC ∧
      Indiff cmdpPref cmdpDistBCont cmdpDistC ∧
      Indiff cmdpPref
        (FinDist.mix 0 le_rfl zero_le_one cmdpDistA cmdpDistC)
        cmdpDistBCont := by
  have hindiff : Indiff cmdpPref cmdpDistBCont cmdpDistC := by
    refine ⟨?_, ?_⟩
    · rw [cmdpPref_iff]
      refine Or.inr (Or.inl ⟨cmdpFeasible_cmdpDistBCont, cmdpFeasible_cmdpDistC, ?_⟩)
      rw [expect_cmdpDistBCont.1, expect_cmdpDistC.1]
    · rw [cmdpPref_iff]
      refine Or.inr (Or.inl ⟨cmdpFeasible_cmdpDistC, cmdpFeasible_cmdpDistBCont, ?_⟩)
      rw [expect_cmdpDistBCont.1, expect_cmdpDistC.1]
  refine ⟨cmdpFeasible_cmdpDistC, hindiff, ?_⟩
  rw [FinDist.mix_zero]
  exact hindiff.symm

/-- Repaired Constrained MDP continuity counterexample (Section 7.2, lines 675–679): taking the
infeasible history $C = LL$ (`cmdpDistB`, where $\mathbf{E}[r_2] = -1 < 0$), we have $A \succ
B_{\mathrm{cont}} \succ C$, yet there is no $p \in [0, 1]$ such that $p A + (1 - p) C \sim
B_{\mathrm{cont}}$ (Axiom 4) and no $p \in [0, 1]$ such that $p B_{\mathrm{cont}} + (1 - p) C \sim
A$ (line 678). -/
theorem cmdp_continuity_repaired_infeasible_C :
    StrictPref cmdpPref cmdpDistA cmdpDistBCont ∧
      StrictPref cmdpPref cmdpDistBCont cmdpDistB ∧
      (∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
        ¬ Indiff cmdpPref (FinDist.mix p hp0 hp1 cmdpDistA cmdpDistB) cmdpDistBCont) ∧
      (∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
        ¬ Indiff cmdpPref (FinDist.mix p hp0 hp1 cmdpDistBCont cmdpDistB) cmdpDistA) := by
  have hAB : StrictPref cmdpPref cmdpDistA cmdpDistBCont := by
    rw [strictPref_iff, cmdpPref_iff, cmdpPref_iff]
    refine ⟨Or.inr (Or.inl ⟨cmdpFeasible_cmdpDistA, cmdpFeasible_cmdpDistBCont, ?_⟩), ?_⟩
    · rw [expect_cmdpDistA.1, expect_cmdpDistBCont.1]
      norm_num
    · rintro (⟨_, hnA⟩ | ⟨_, _, hle⟩ | ⟨hnB, _⟩)
      · exact hnA cmdpFeasible_cmdpDistA
      · have h1 := expect_cmdpDistA.1
        have h2 := expect_cmdpDistBCont.1
        linarith
      · exact hnB cmdpFeasible_cmdpDistBCont
  have hBC : StrictPref cmdpPref cmdpDistBCont cmdpDistB := by
    rw [strictPref_iff, cmdpPref_iff, cmdpPref_iff]
    refine ⟨Or.inl ⟨cmdpFeasible_cmdpDistBCont, not_cmdpFeasible_cmdpDistB⟩, ?_⟩
    rintro (⟨hB, _⟩ | ⟨hB, _, _⟩ | ⟨_, hnBc⟩)
    · exact not_cmdpFeasible_cmdpDistB hB
    · exact not_cmdpFeasible_cmdpDistB hB
    · exact hnBc cmdpFeasible_cmdpDistBCont
  refine ⟨hAB, hBC, ?_, ?_⟩
  · intro p hp0 hp1 hind
    rcases hind with ⟨hind1, hind2⟩
    rcases lt_or_eq_of_le hp1 with hlt1 | rfl
    · have hinfeas : ¬ cmdpFeasible (FinDist.mix p hp0 hp1 cmdpDistA cmdpDistB) := by
        rw [cmdpFeasible_iff, FinDist.expect_mix, expect_cmdpDistA.2, expect_cmdpDistB.2]
        linarith
      rw [cmdpPref_iff] at hind1
      rcases hind1 with ⟨hfeas, _⟩ | ⟨hfeas, _, _⟩ | ⟨_, hnBc⟩
      · exact hinfeas hfeas
      · exact hinfeas hfeas
      · exact hnBc cmdpFeasible_cmdpDistBCont
    · rw [FinDist.mix_one] at hind2
      exact (Order.strictPart_iff.mp hAB).2 hind2
  · intro p hp0 hp1 hind
    rcases hind with ⟨hind1, _⟩
    rcases lt_or_eq_of_le hp1 with hlt1 | rfl
    · have hinfeas : ¬ cmdpFeasible (FinDist.mix p hp0 hp1 cmdpDistBCont cmdpDistB) := by
        rw [cmdpFeasible_iff, FinDist.expect_mix, expect_cmdpDistBCont.2, expect_cmdpDistB.2]
        linarith
      rw [cmdpPref_iff] at hind1
      rcases hind1 with ⟨hfeas, _⟩ | ⟨hfeas, _, _⟩ | ⟨_, hnA⟩
      · exact hinfeas hfeas
      · exact hinfeas hfeas
      · exact hnA cmdpFeasible_cmdpDistA
    · rw [FinDist.mix_one] at hind1
      exact (Order.strictPart_iff.mp hAB).2 hind1

/-- Constrained MDP preferences in Figure 2 violate the vNM Continuity axiom (Axiom 4, Section
7.2, lines 675–679). -/
theorem not_isContinuousPref_cmdpPref : ¬ IsContinuousPref cmdpPref := by
  dsimp only [IsContinuousPref]
  rw [GameTheory.isContinuousPref_iff]
  intro hcont
  obtain ⟨hAB, hBC, hno, _⟩ := cmdp_continuity_repaired_infeasible_C
  obtain ⟨p, hp0, hp1, hind⟩ := hcont cmdpDistA cmdpDistBCont cmdpDistB
    (Order.strictPart_iff.mp hAB).1 (Order.strictPart_iff.mp hBC).1
  exact hno p hp0 hp1 hind

end ConstrainedMDP

/-! ### Section 7.2: Risk-Sensitive Variance-Penalized Return Counterexample -/

section RiskSensitive

variable {T : Type*}

/-- Undiscounted cumulative return of a history `h : List T` under step reward `r : T → ℝ`. -/
def undiscountedReturn (r : T → ℝ) (h : List T) : ℝ := discountedReturn r (fun _ ↦ 1) h

/-- Definitional unfolding of `undiscountedReturn`. -/
theorem undiscountedReturn_def (r : T → ℝ) (h : List T) :
    undiscountedReturn r h = discountedReturn r (fun _ ↦ 1) h := by
  unfold undiscountedReturn; rfl

/-- Undiscounted return of the empty history is `0`. -/
@[simp]
theorem undiscountedReturn_nil (r : T → ℝ) : undiscountedReturn r [] = 0 := by
  rw [undiscountedReturn_def, discountedReturn_nil]

/-- Undiscounted return of `t :: h` is `r t + undiscountedReturn r h`. -/
@[simp]
theorem undiscountedReturn_cons (r : T → ℝ) (t : T) (h : List T) :
    undiscountedReturn r (t :: h) = r t + undiscountedReturn r h := by
  simp [undiscountedReturn_def]

/-- Expected undiscounted return $\mu(D) = \mathbf{E}_D[R]$ of `D : FinDist (List T)`. -/
noncomputable def meanReturn (r : T → ℝ) (D : FinDist (List T)) : ℝ :=
  FinDist.expect (undiscountedReturn r) D

/-- Definitional unfolding of `meanReturn`. -/
theorem meanReturn_def (r : T → ℝ) (D : FinDist (List T)) :
    meanReturn r D = FinDist.expect (undiscountedReturn r) D := by
  unfold meanReturn; rfl

/-- Variance of the undiscounted return $\mathrm{Var}_D(R) = \mathbf{E}_D[(R - \mu(D))^2]$. -/
noncomputable def returnVariance (r : T → ℝ) (D : FinDist (List T)) : ℝ :=
  FinDist.expect (fun h ↦ (undiscountedReturn r h - meanReturn r D) ^ 2) D

/-- Definitional unfolding of `returnVariance`. -/
theorem returnVariance_def (r : T → ℝ) (D : FinDist (List T)) :
    returnVariance r D =
      FinDist.expect (fun h ↦ (undiscountedReturn r h - meanReturn r D) ^ 2) D := by
  unfold returnVariance; rfl

/-- Variance of the return under any Dirac history distribution is `0`. -/
@[simp]
theorem returnVariance_dirac (r : T → ℝ) (h : List T) :
    returnVariance r (FinDist.dirac h) = 0 := by
  simp [returnVariance_def, meanReturn_def]

/-- Variance-penalized mean return utility functional $U_\lambda(D) = \mu(D) - \lambda
\mathrm{Var}_D(R)$ (Section 7.2, line 690). -/
noncomputable def variancePenalizedUtility (r : T → ℝ) (lam : ℝ) (D : FinDist (List T)) : ℝ :=
  meanReturn r D - lam * returnVariance r D

/-- Definitional unfolding of `variancePenalizedUtility`. -/
theorem variancePenalizedUtility_def (r : T → ℝ) (lam : ℝ) (D : FinDist (List T)) :
    variancePenalizedUtility r lam D = meanReturn r D - lam * returnVariance r D := by
  unfold variancePenalizedUtility; rfl

/-- On any Dirac history distribution, the variance-penalized utility equals the undiscounted
return. -/
@[simp]
theorem variancePenalizedUtility_dirac (r : T → ℝ) (lam : ℝ) (h : List T) :
    variancePenalizedUtility r lam (FinDist.dirac h) = undiscountedReturn r h := by
  simp [variancePenalizedUtility_def, meanReturn_def]

/-- Risk-sensitive preference relation on `FinDist (List T)` induced by maximizing the
variance-penalized mean return `variancePenalizedUtility r lam` (Section 7.2, line 690). -/
def riskPref (r : T → ℝ) (lam : ℝ) (A B : FinDist (List T)) : Prop :=
  variancePenalizedUtility r lam B ≤ variancePenalizedUtility r lam A

/-- Definitional unfolding of `riskPref`. -/
theorem riskPref_def (r : T → ℝ) (lam : ℝ) (A B : FinDist (List T)) :
    riskPref r lam A B =
      (variancePenalizedUtility r lam B ≤ variancePenalizedUtility r lam A) := by
  unfold riskPref; rfl

/-- Characterization of `riskPref`. -/
@[simp, grind =]
theorem riskPref_iff (r : T → ℝ) (lam : ℝ) (A B : FinDist (List T)) :
    riskPref r lam A B ↔
      variancePenalizedUtility r lam B ≤ variancePenalizedUtility r lam A := by
  rw [riskPref_def]

/-- `riskPref r lam` satisfies Completeness (Axiom 1). -/
theorem isCompletePref_riskPref (r : T → ℝ) (lam : ℝ) : IsCompletePref (riskPref r lam) := by
  rw [isCompletePref_iff]
  intro A B
  simp only [riskPref_iff]
  exact le_total _ _

/-- `riskPref r lam` satisfies Transitivity (Axiom 2). -/
theorem isTransitivePref_riskPref (r : T → ℝ) (lam : ℝ) : IsTransitivePref (riskPref r lam) := by
  rw [isTransitivePref_iff]
  intro _ _ _ hAB hBC
  simp only [riskPref_iff] at hAB hBC ⊢
  exact le_trans hBC hAB

/-- Step reward on `Bool` from Section 7.2 (line 690): `0` on `false` and `1` on `true`. -/
def riskStepReward (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional unfolding of `riskStepReward`. -/
theorem riskStepReward_def (b : Bool) : riskStepReward b = if b then 1 else 0 := by
  unfold riskStepReward; rfl

/-- `riskStepReward false = 0`. -/
@[simp]
theorem riskStepReward_false : riskStepReward false = 0 := by
  rw [riskStepReward_def]; rfl

/-- `riskStepReward true = 1`. -/
@[simp]
theorem riskStepReward_true : riskStepReward true = 1 := by
  rw [riskStepReward_def]; rfl

/-- The undiscounted return of `List.replicate n true` under `riskStepReward` is `(n : ℝ)`. -/
@[simp]
theorem undiscountedReturn_replicate_true (n : ℕ) :
    undiscountedReturn riskStepReward (List.replicate n true) = n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, undiscountedReturn_cons, riskStepReward_true, ih, Nat.cast_add,
      Nat.cast_one, add_comm]

/-- For every positive variance penalty $\lambda > 0$, the variance-penalized preference relation
`riskPref riskStepReward lam` violates the vNM Independence axiom (Axiom 3). -/
theorem riskPref_not_isIndependentPref {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsIndependentPref (riskPref riskStepReward lam) := by
  dsimp only [IsIndependentPref]
  rw [GameTheory.isIndependentPref_iff]
  intro hind
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / lam)
  set n : ℕ := k + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_gt : 2 / lam < (n : ℝ) := lt_trans hk (by exact_mod_cast Nat.lt_succ_self k)
  have hlam_n : 2 < lam * (n : ℝ) := (div_lt_iff₀' hlam).mp hn_gt
  set A : FinDist (List Bool) := FinDist.dirac (List.replicate n true)
  set B : FinDist (List Bool) := FinDist.dirac [false]
  have hAB : riskPref riskStepReward lam A B := by
    simp only [A, B, riskPref_iff, variancePenalizedUtility_dirac,
      undiscountedReturn_replicate_true, undiscountedReturn_cons, undiscountedReturn_nil,
      riskStepReward_false, add_zero]
    exact hn_pos.le
  have hmix := (hind A B B (1 / 2) (by norm_num) (by norm_num)).mp hAB
  change riskPref riskStepReward lam
    (FinDist.mix (1 / 2) (by norm_num) (by norm_num) A B)
    (FinDist.mix (1 / 2) (by norm_num) (by norm_num) B B) at hmix
  rw [FinDist.mix_self, riskPref_iff] at hmix
  have hUB : variancePenalizedUtility riskStepReward lam B = 0 := by simp [B]
  have hUAB :
      variancePenalizedUtility riskStepReward lam
        (FinDist.mix (1 / 2) (by norm_num) (by norm_num) A B) =
      (n : ℝ) / 2 - lam * ((n : ℝ) ^ 2 / 4) := by
    simp only [A, B, variancePenalizedUtility_def, returnVariance_def, meanReturn_def,
      FinDist.expect_mix, FinDist.expect_dirac, undiscountedReturn_replicate_true,
      undiscountedReturn_cons, undiscountedReturn_nil, riskStepReward_false, add_zero]
    ring
  rw [hUB, hUAB] at hmix
  nlinarith

/-- For every nonzero variance penalty $\lambda \ne 0$ (in particular, for every $\lambda > 0$),
the variance-penalized preference relation `riskPref riskStepReward lam` violates Temporal
$\gamma$-Indifference (Axiom 5) for every nonnegative discount function $\gamma : \mathrm{Bool}
\to \mathbb{R}_{\ge 0}$ (Section 7.2, line 693). -/
theorem riskPref_not_isTemporalGammaIndifferent {lam : ℝ} (hlam : lam ≠ 0)
    (γ : Bool → ℝ) (hγ : ∀ t, 0 ≤ γ t) :
    ¬ IsTemporalGammaIndifferent (riskPref riskStepReward lam) γ hγ := by
  rw [isTemporalGammaIndifferent_iff]
  intro htemp
  set p : ℝ := 1 / (γ true + 1)
  set A₁ : FinDist (List Bool) :=
    FinDist.mix (1 / 2) (by norm_num) (by norm_num)
      (FinDist.dirac [true, true]) (FinDist.dirac [false])
  set B₁ : FinDist (List Bool) := FinDist.dirac [true]
  set M₁ := FinDist.mix p (inv_add_one_nonneg (hγ true))
    (inv_add_one_le_one (hγ true)) (prependTrans true A₁) B₁
  set M₂ := FinDist.mix p (inv_add_one_nonneg (hγ true))
    (inv_add_one_le_one (hγ true)) (prependTrans true B₁) A₁
  rcases htemp A₁ B₁ true with ⟨h1a, h1b⟩
  rw [riskPref_iff] at h1a h1b
  have h1_eq : variancePenalizedUtility riskStepReward lam M₁ =
      variancePenalizedUtility riskStepReward lam M₂ := le_antisymm h1b h1a
  have h1_calc : variancePenalizedUtility riskStepReward lam M₁ -
      variancePenalizedUtility riskStepReward lam M₂ = -lam * (2 * p - 1) := by
    simp only [M₁, M₂, A₁, B₁, variancePenalizedUtility_def, returnVariance_def, meanReturn_def,
      prependTrans_mix, prependTrans_dirac, FinDist.expect_mix, FinDist.expect_dirac,
      undiscountedReturn_cons, undiscountedReturn_nil, riskStepReward_true, riskStepReward_false]
    ring
  have hp_half : p = 1 / 2 := by
    have hzero : -lam * (2 * p - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hlam0 | hp
    · exact absurd (neg_eq_zero.mp hlam0) hlam
    · linarith
  set A₂ : FinDist (List Bool) := FinDist.dirac [true]
  set B₂ : FinDist (List Bool) := FinDist.dirac [false]
  set N₁ := FinDist.mix p (inv_add_one_nonneg (hγ true))
    (inv_add_one_le_one (hγ true)) (prependTrans true A₂) B₂
  set N₂ := FinDist.mix p (inv_add_one_nonneg (hγ true))
    (inv_add_one_le_one (hγ true)) (prependTrans true B₂) A₂
  rcases htemp A₂ B₂ true with ⟨h2a, h2b⟩
  rw [riskPref_iff] at h2a h2b
  have h2_eq : variancePenalizedUtility riskStepReward lam N₁ =
      variancePenalizedUtility riskStepReward lam N₂ := le_antisymm h2b h2a
  have h2_calc : variancePenalizedUtility riskStepReward lam N₁ -
      variancePenalizedUtility riskStepReward lam N₂ =
      (2 * p - 1) - 4 * lam * p * (1 - p) := by
    simp only [N₁, N₂, A₂, B₂, variancePenalizedUtility_def, returnVariance_def, meanReturn_def,
      prependTrans_dirac, FinDist.expect_mix, FinDist.expect_dirac,
      undiscountedReturn_cons, undiscountedReturn_nil, riskStepReward_true, riskStepReward_false]
    ring
  have h2_zero : (2 * p - 1) - 4 * lam * p * (1 - p) = 0 := by linarith [h2_eq, h2_calc]
  rw [hp_half] at h2_zero
  exact hlam (by linarith)

/-- The two-step history distribution induced by an uncontrolled uniform first step (`false` or
`true` with probability `1 / 2` each) followed by any history-independent (Markov) stochastic
second-step policy choosing `true` with probability `q` and `false` with probability `1 - q`. -/
noncomputable def twoStepMarkovRiskDist (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    FinDist (List Bool) :=
  FinDist.mix (1 / 2) (by norm_num) (by norm_num)
    (FinDist.mix q hq0 hq1 (FinDist.dirac [false, true]) (FinDist.dirac [false, false]))
    (FinDist.mix q hq0 hq1 (FinDist.dirac [true, true]) (FinDist.dirac [true, false]))

/-- Definitional unfolding of `twoStepMarkovRiskDist`. -/
theorem twoStepMarkovRiskDist_def (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    twoStepMarkovRiskDist q hq0 hq1 =
      FinDist.mix (1 / 2) (by norm_num) (by norm_num)
        (FinDist.mix q hq0 hq1 (FinDist.dirac [false, true]) (FinDist.dirac [false, false]))
        (FinDist.mix q hq0 hq1 (FinDist.dirac [true, true]) (FinDist.dirac [true, false])) := by
  unfold twoStepMarkovRiskDist; rfl

/-- Exact closed-form formula for the variance-penalized utility of `twoStepMarkovRiskDist q`. -/
theorem variancePenalizedUtility_twoStepMarkovRiskDist (lam q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    variancePenalizedUtility riskStepReward lam (twoStepMarkovRiskDist q hq0 hq1) =
      1 / 2 + q - lam * (1 / 4 + q * (1 - q)) := by
  simp only [twoStepMarkovRiskDist_def, variancePenalizedUtility_def, returnVariance_def,
    meanReturn_def, FinDist.expect_mix, FinDist.expect_dirac, undiscountedReturn_cons,
    undiscountedReturn_nil, riskStepReward_false, riskStepReward_true]
  ring

/-- Universal two-step non-Markov optimality theorem (Section 7.2, lines 690–691): when the first
step produces an uncontrolled uniform mixture of reward `0` (`false`) and reward `1` (`true`), the
history-dependent continuation choosing the opposite reward on the second step (`D_opp`, achieving
deterministic return `1` and zero variance) is strictly preferred under `riskPref riskStepReward
lam` to EVERY history-independent (Markov) stochastic second-step policy `q ∈ [0, 1]` whenever
$\lambda > 2$. -/
theorem riskPref_two_step_opposite_beats_all_markov {lam : ℝ} (hlam : 2 < lam)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let D_opp :=
      FinDist.mix (1 / 2) (by norm_num) (by norm_num)
        (FinDist.dirac [false, true]) (FinDist.dirac [true, false])
    StrictPref (riskPref riskStepReward lam) D_opp (twoStepMarkovRiskDist q hq0 hq1) := by
  intro D_opp
  have hU_opp : variancePenalizedUtility riskStepReward lam D_opp = 1 := by
    simp only [D_opp, variancePenalizedUtility_def, returnVariance_def, meanReturn_def,
      FinDist.expect_mix, FinDist.expect_dirac, undiscountedReturn_cons, undiscountedReturn_nil,
      riskStepReward_false, riskStepReward_true]
    ring
  have hU_markov := variancePenalizedUtility_twoStepMarkovRiskDist lam q hq0 hq1
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hquad : 0 ≤ lam * q * (1 - q) := by positivity
  have hdiff :
      variancePenalizedUtility riskStepReward lam (twoStepMarkovRiskDist q hq0 hq1) <
        variancePenalizedUtility riskStepReward lam D_opp := by
    rw [hU_opp, hU_markov]
    nlinarith
  rw [strictPref_iff, riskPref_iff, riskPref_iff]
  exact ⟨hdiff.le, not_le.mpr hdiff⟩

/-- Two-step non-Markov optimal continuation theorem for deterministic Markov policies (Section 7.2,
lines 690–691): the history-dependent opposite-reward continuation `D_opp` is strictly preferred
under `riskPref riskStepReward lam` to both deterministic history-independent second-step choices
whenever $\lambda > 2$. -/
theorem riskPref_two_step_opposite_action_optimal {lam : ℝ} (hlam : 2 < lam) :
    let D_opp :=
      FinDist.mix (1 / 2) (by norm_num) (by norm_num)
        (FinDist.dirac [false, true]) (FinDist.dirac [true, false])
    let D_const0 :=
      FinDist.mix (1 / 2) (by norm_num) (by norm_num)
        (FinDist.dirac [false, false]) (FinDist.dirac [true, false])
    let D_const1 :=
      FinDist.mix (1 / 2) (by norm_num) (by norm_num)
        (FinDist.dirac [false, true]) (FinDist.dirac [true, true])
    StrictPref (riskPref riskStepReward lam) D_opp D_const0 ∧
      StrictPref (riskPref riskStepReward lam) D_opp D_const1 := by
  intro D_opp D_const0 D_const1
  have h0 : twoStepMarkovRiskDist 0 le_rfl zero_le_one = D_const0 := by
    rw [twoStepMarkovRiskDist_def, FinDist.mix_zero, FinDist.mix_zero]
  have h1 : twoStepMarkovRiskDist 1 zero_le_one le_rfl = D_const1 := by
    rw [twoStepMarkovRiskDist_def, FinDist.mix_one, FinDist.mix_one]
  refine ⟨?_, ?_⟩
  · simpa only [h0] using riskPref_two_step_opposite_beats_all_markov hlam 0 le_rfl zero_le_one
  · simpa only [h1] using riskPref_two_step_opposite_beats_all_markov hlam 1 zero_le_one le_rfl

end RiskSensitive

end Papers.arxiv_2212_10420

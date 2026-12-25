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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The von Neumann–Morgenstern Utility Theorem and Strategic Equivalence

Formalization of Section 3 (Theorem 3.1, , and the history-dependent incremental
reward corollary) and Section 9 (Definition 1 and Lemma 9.1, ) of Bowling,
Martin, Abel, and Dabney, *Settling the Reward Hypothesis* (`arXiv:2212.10420v2`,
`icml_paper.tex`), specializing the general convex-space theorems
in `PaperLib.Optimization.GameTheory.VonNeumannMorgenstern` to
`FinDist α = Convexity.StdSimplex ℝ α`.

## Main declarations

- `strategicallyEquivalent_iff_exists_pos_affine`: strategic equivalence of mixture-affine utility
  functions is equivalent to positive-affine equivalence (Section 9, Definition 1 & Lemma 9.1).
- `isVNMPreference_of_representsPref_of_isMixtureAffine`, `exists_utility_of_isVNMPreference`,
  `vnm_utility_theorem`, `vnm_utility_theorem_expect`, `vnm_utility_unique_pos_affine`:
  the von Neumann–Morgenstern Utility Theorem (existence, expectation/mixture-affinity form, and
  uniqueness up to positive affine transformation, Section 3, Theorem 3.1).
- `incrementalHistoryReward`, `historyReturn`, `sum_incrementalHistoryReward`,
  `historyRewardHypothesis_of_isVNMPreference`: the history-dependent incremental reward
  `r(t; h) = u(h · t) - u(h)`, its telescoping sum, and the Section 3 corollary that Axioms 1–4
  suffice for the non-Markov (history-dependent) reward hypothesis.

## Source correspondence

Corresponds to `icml_paper.tex` (`arXiv:2212.10420v2`):
- Section 3 (, lines 262–275):
  `isVNMPreference_of_representsPref_of_isMixtureAffine`, `exists_utility_of_isVNMPreference`,
  `vnm_utility_theorem`, `vnm_utility_theorem_expect`, `vnm_utility_unique_pos_affine`,
  `incrementalHistoryReward`, `historyReturn`, `sum_incrementalHistoryReward`,
  `historyRewardHypothesis_of_isVNMPreference`.
- Section 9 (Definition 1 and Lemma 9.1, , lines 840–882):
  `strategicallyEquivalent_iff_exists_pos_affine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_10420

open Convexity Order GameTheory

/-! ### Section 9: Strategic Equivalence and Positive Affine Transformations -/

section StrategicEquivalence

variable {α : Type*}

/-- **Lemma 9.1**: Two mixture-affine utility functions `u₁` and `u₂`
on `FinDist α` are strategically equivalent if and only if there exist constants `a` and `b > 0`
such that `u₁ A = a + b * u₂ A` for all `A : FinDist α`. -/
theorem strategicallyEquivalent_iff_exists_pos_affine {u₁ u₂ : FinDist α → ℝ}
    (hu₁ : IsMixtureAffine u₁) (hu₂ : IsMixtureAffine u₂) :
    StrategicallyEquivalent u₁ u₂ ↔
      ∃ (a b : ℝ), 0 < b ∧ ∀ A : FinDist α, u₁ A = a + b * u₂ A :=
  GameTheory.strategicallyEquivalent_iff_exists_pos_affine hu₁ hu₂

end StrategicEquivalence

/-! ### Section 3: The von Neumann–Morgenstern Utility Theorem -/

section VNMUtilityTheorem

variable {α : Type*}

/-- Reverse direction of Theorem 3.1: any preference relation represented by a mixture-affine
utility functional satisfies the four vNM rationality axioms. -/
theorem isVNMPreference_of_representsPref_of_isMixtureAffine
    {pref : FinDist α → FinDist α → Prop} {u : FinDist α → ℝ}
    (hrep : RepresentsPref pref u) (hu : IsMixtureAffine u) :
    IsVNMPreference pref :=
  GameTheory.isVNMPreference_of_representsPreference_of_isAffineMap hrep hu

/-- Forward direction of Theorem 3.1: every preference relation on `FinDist α` satisfying the four
vNM rationality axioms admits a representing mixture-affine utility functional. -/
theorem exists_utility_of_isVNMPreference {pref : FinDist α → FinDist α → Prop}
    (hV : IsVNMPreference pref) :
    ∃ u : FinDist α → ℝ, RepresentsPref pref u ∧ IsMixtureAffine u :=
  GameTheory.exists_utility_of_isVNMPreference hV

/-- **Theorem 3.1** (von Neumann–Morgenstern Utility Theorem, ):
A binary preference relation `pref` on `FinDist α` satisfies Axioms 1–4 if and only if there exists
a utility function `u : FinDist α → ℝ` satisfying (1) `pref A B ↔ u B ≤ u A` for all `A, B`, and
(2) `u A = FinDist.expect (fun x ↦ u (FinDist.dirac x)) A` for all `A` (equivalently
`IsMixtureAffine u`). -/
theorem vnm_utility_theorem {pref : FinDist α → FinDist α → Prop} :
    IsVNMPreference pref ↔
      ∃ u : FinDist α → ℝ,
        (∀ A B : FinDist α, pref A B ↔ u B ≤ u A) ∧
          (∀ A : FinDist α, u A = FinDist.expect (fun x ↦ u (FinDist.dirac x)) A) := by
  constructor
  · intro hV
    obtain ⟨u, hrep, hu⟩ := exists_utility_of_isVNMPreference hV
    exact ⟨u, hrep, isMixtureAffine_iff_eq_expect.mp hu⟩
  · rintro ⟨u, hrep, hexp⟩
    exact isVNMPreference_of_representsPref_of_isMixtureAffine hrep
      (isMixtureAffine_iff_eq_expect.mpr hexp)

/-- **Theorem 3.1 (Expectation form)**:
A binary preference relation `pref` on `FinDist α` satisfies the four vNM rationality axioms if
and only if there exists a base-outcome utility function `f : α → ℝ` whose expectation
`FinDist.expect f` represents `pref`. -/
theorem vnm_utility_theorem_expect {pref : FinDist α → FinDist α → Prop} :
    IsVNMPreference pref ↔
      ∃ f : α → ℝ, ∀ A B : FinDist α, pref A B ↔ FinDist.expect f B ≤ FinDist.expect f A :=
  GameTheory.vnm_utility_theorem_expect

/-- **Theorem 3.1 (Uniqueness up to positive affine transformation)**:
If `u₁` and `u₂` are two mixture-affine utility functions on `FinDist α` that both represent the
same preference relation `pref`, then there exist constants `a` and `b > 0` such that
`u₁ A = a + b * u₂ A` for all `A : FinDist α`. -/
theorem vnm_utility_unique_pos_affine {pref : FinDist α → FinDist α → Prop}
    {u₁ u₂ : FinDist α → ℝ}
    (hrep₁ : RepresentsPref pref u₁) (hrep₂ : RepresentsPref pref u₂)
    (hu₁ : IsMixtureAffine u₁) (hu₂ : IsMixtureAffine u₂) :
    ∃ (a b : ℝ), 0 < b ∧ ∀ A : FinDist α, u₁ A = a + b * u₂ A :=
  GameTheory.vnm_utility_unique_pos_affine hrep₁ hrep₂ hu₁ hu₂

end VNMUtilityTheorem

/-! ### Section 3: History-Dependent Incremental Reward Corollary -/

section IncrementalHistoryReward

variable {T O A : Type*}

/-- The history-dependent incremental reward `r(t; h) = u(h · t) - u(h)` defined as the change in
utility from appending transition `t` to history `h` (Section 3, lines 274–275). -/
noncomputable def incrementalHistoryReward (u : FinDist (List T) → ℝ) (h : List T) (t : T) : ℝ :=
  u (FinDist.dirac (h ++ [t])) - u (FinDist.dirac h)

/-- Definitional unfolding of `incrementalHistoryReward`. -/
theorem incrementalHistoryReward_def (u : FinDist (List T) → ℝ) (h : List T) (t : T) :
    incrementalHistoryReward u h t = u (FinDist.dirac (h ++ [t])) - u (FinDist.dirac h) := by
  unfold incrementalHistoryReward; rfl

/-- Cumulative sum of a history-dependent reward `r : List T → T → ℝ` along a finite history `h`. -/
def historyReturn (r : List T → T → ℝ) (h : List T) : ℝ :=
  ∑ i : Fin h.length, r (h.take i.1) (h.get i)

/-- Definitional unfolding of `historyReturn`. -/
theorem historyReturn_def (r : List T → T → ℝ) (h : List T) :
    historyReturn r h = ∑ i : Fin h.length, r (h.take i.1) (h.get i) := by
  unfold historyReturn; rfl

private lemma sum_incrementalHistoryReward_aux (u : FinDist (List T) → ℝ) :
    ∀ (p h : List T),
      (∑ i : Fin h.length, incrementalHistoryReward u (p ++ h.take i.1) (h.get i)) =
        u (FinDist.dirac (p ++ h)) - u (FinDist.dirac p)
  | p, [] => by simp
  | p, t :: hs => by
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    have h0 :
        incrementalHistoryReward u (p ++ (t :: hs).take (0 : Fin (hs.length + 1)).1)
          ((t :: hs).get 0) =
        u (FinDist.dirac (p ++ [t])) - u (FinDist.dirac p) := by
      simp [incrementalHistoryReward_def]
    have hsucc : ∀ k : Fin hs.length,
        incrementalHistoryReward u (p ++ (t :: hs).take k.succ.1) ((t :: hs).get k.succ) =
          incrementalHistoryReward u ((p ++ [t]) ++ hs.take k.1) (hs.get k) := by
      intro k
      simp [incrementalHistoryReward_def, List.append_assoc]
    rw [h0]
    simp_rw [hsucc]
    rw [sum_incrementalHistoryReward_aux u (p ++ [t]) hs]
    simp only [List.append_assoc, List.singleton_append]
    ring

/-- The sum of the history-dependent incremental rewards `r(h_i; h_{<i})` along any finite history
`h` telescopes to the utility difference `u(h) - u([])` (Section 3, lines 274–275). -/
theorem sum_incrementalHistoryReward (u : FinDist (List T) → ℝ) (h : List T) :
    historyReturn (incrementalHistoryReward u) h =
      u (FinDist.dirac h) - u (FinDist.dirac []) := by
  rw [historyReturn_def]
  simpa using sum_incrementalHistoryReward_aux u [] h

/-- **Section 3 Corollary** (`icml_paper.tex`, lines 274–275): Axioms 1–4 alone suffice for the
reward hypothesis with a history-dependent reward `r(t; h) = u(h · t) - u(h)`: expected cumulative
history-dependent return induces the exact same policy preference ordering as `PolicyPrefGoal` in
every environment. -/
theorem historyRewardHypothesis_of_isVNMPreference
    {pref : FinDist (List (O × A)) → FinDist (List (O × A)) → Prop}
    (hV : IsVNMPreference pref) :
    ∃ r : List (O × A) → (O × A) → ℝ,
      ∀ (e : Environment O A) (π₁ π₂ : Policy O A),
        PolicyPrefGoal pref e π₁ π₂ ↔
          ∃ N : ℕ, ∀ n ≥ N,
            FinDist.expect (historyReturn r) (inducedHistDist e π₂ n) ≤
              FinDist.expect (historyReturn r) (inducedHistDist e π₁ n) := by
  obtain ⟨u, hrep, hu⟩ := exists_utility_of_isVNMPreference hV
  refine ⟨incrementalHistoryReward u, fun e π₁ π₂ ↦ ?_⟩
  rw [policyPrefGoal_iff]
  have hexp : ∀ D : FinDist (List (O × A)),
      FinDist.expect (historyReturn (incrementalHistoryReward u)) D =
        u D - u (FinDist.dirac []) := by
    intro D
    have hfun : historyReturn (incrementalHistoryReward u) =
        fun h ↦ u (FinDist.dirac h) - u (FinDist.dirac []) :=
      funext (sum_incrementalHistoryReward u)
    rw [hfun, FinDist.expect_sub, FinDist.expect_const, ← isMixtureAffine_iff_eq_expect.mp hu D]
  constructor <;> rintro ⟨N, hN⟩ <;> refine ⟨N, fun n hn ↦ ?_⟩
  · rw [hexp, hexp]
    linarith [(hrep _ _).mp (hN n hn)]
  · have hle := hN n hn
    rw [hexp, hexp] at hle
    exact (hrep _ _).mpr (by linarith)

end IncrementalHistoryReward

end Papers.arxiv_2212_10420

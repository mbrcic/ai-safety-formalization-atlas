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

public import PaperLib.Compat.FinsuppMapDomain
public import PaperLib.Optimization.GameTheory.VonNeumannMorgenstern
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations for Settling the Reward Hypothesis

Core probability, preference, history, and sequential decision-making definitions for the
formalization of Bowling, Martin, Abel, and Dabney, *Settling the Reward Hypothesis*
(`arXiv:2212.10420v2`, `icml_paper.tex`), built directly on
Mathlib's `Convexity.StdSimplex ℝ`, `Order.IsPreferenceRel`/`Order.RepresentsPreference`, and
`GameTheory.IsVNMPreference`.

## Main declarations

- `FinDist`, `FinDist.dirac`, `FinDist.mix`, `FinDist.map`, `FinDist.bind`, `FinDist.expect`:
  canonical finitely supported probability distributions (`Convexity.StdSimplex ℝ`) with Dirac
  point masses, binary mixtures, pushforwards, monadic composition, and expectations.
- `StrictPref`, `Indiff`, `IsCompletePref`, `IsTransitivePref`, `IsIndependentPref`,
  `IsContinuousPref`, `IsVNMPreference`, `RepresentsPref`, `IsMixtureAffine`,
  `StrategicallyEquivalent`: preference relations, the four vNM rationality axioms, and
  expected-utility affinity bridged to `Order` and `GameTheory`.
- `prependTrans`, `prependHist`, `discountedReturn`, `prediscountedStepReward`,
  `discountedReturn_eq_sum_prediscountedStepReward`, `IsTemporalGammaIndifferent`:
  history prepending, transition-dependent discounted returns, pre-discounted step rewards, and
  the Temporal `γ`-Indifference axiom.
- `Environment`, `Policy`, `inducedHistDist`, `histTrajectoryProb`, `inducedHistDist_apply`,
  `nStepValue`, `PolicyPrefGoal`, `PolicyPrefReward`, `RewardHypothesisHolds`: subjective-goal
  environments, policies, `n`-step induced history distributions, `n`-step values, and the
  reward hypothesis formulation.
- `ObjectivePolicyPrefGoal`, `objectiveNStepValue`, `ObjectivePolicyPrefReward`,
  `ObjectivePolicyStrictPrefReward`: objective-goal policy comparison predicates over designer
  observation histories.

## Source correspondence

Corresponds to `icml_paper.tex` (`arXiv:2212.10420v2`):
- Section 2.1 (Footnote 3, ,
  ): `FinDist`, `FinDist.dirac`, `FinDist.mix`, `FinDist.map`,
  `FinDist.bind`, `FinDist.expect`, `StrictPref`, `Indiff`, `Environment`, `Policy`,
  `inducedHistDist`, `histTrajectoryProb`, `inducedHistDist_apply`, `PolicyPrefGoal`.
- Section 2.2: `discountedReturn`,
  `prediscountedStepReward`, `discountedReturn_eq_sum_prediscountedStepReward`, `nStepValue`,
  `PolicyPrefReward`, `RewardHypothesisHolds`.
- Section 3:
  `IsCompletePref`, `IsTransitivePref`, `IsIndependentPref`, `IsContinuousPref`,
  `IsVNMPreference`, `RepresentsPref`, `IsMixtureAffine`.
- Section 4: `prependTrans`, `prependHist`,
  `inv_add_one_nonneg`, `inv_add_one_le_one`, `one_sub_inv_add_one`,
  `IsTemporalGammaIndifferent`.
- Section 5: `ObjectivePolicyPrefGoal`,
  `objectiveNStepValue`, `ObjectivePolicyPrefReward`, `ObjectivePolicyStrictPrefReward`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_10420

open Convexity Order GameTheory

/-! ### Finitely Supported Probability Distributions (`Convexity.StdSimplex ℝ`) -/

/-- Finitely supported real-valued probability distributions `Δ(α)`, realized by Mathlib's
canonical `Convexity.StdSimplex ℝ α`. -/
abbrev FinDist (α : Type*) : Type _ := StdSimplex ℝ α

namespace FinDist

section Basic

variable {α β γ : Type*}

/-- The Dirac point-mass distribution concentrated at `x`. -/
noncomputable abbrev dirac (x : α) : FinDist α := StdSimplex.single x

/-- The convex mixture `p A + (1 - p) B` of two finitely supported probability distributions. -/
noncomputable abbrev mix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : FinDist α) : FinDist α :=
  convexCombPair p (1 - p) hp0 (sub_nonneg.mpr hp1) (add_sub_cancel p 1) A B

/-- Pushforward of a finitely supported probability distribution along `f : α → β`. -/
noncomputable abbrev map (f : α → β) (A : FinDist α) : FinDist β := StdSimplex.map f A

/-- Monadic bind (two-stage sampling) on finitely supported probability distributions. -/
noncomputable abbrev bind (A : FinDist α) (f : α → FinDist β) : FinDist β := iConvexComb A f

/-- Expectation of a real-valued function `u` with respect to a distribution `A`. -/
noncomputable abbrev expect (u : α → ℝ) (A : FinDist α) : ℝ := iConvexComb A u

/-- Evaluating `FinDist.dirac x` at `x` returns `1`. -/
theorem dirac_weights_self (x : α) : (dirac x).weights x = 1 := by
  simp [dirac]

/-- Evaluating `FinDist.dirac x` at `y ≠ x` returns `0`. -/
theorem dirac_weights_of_ne {x y : α} (h : x ≠ y) : (dirac x).weights y = 0 := by
  simp [dirac, h]

/-- The map `x ↦ FinDist.dirac x` is injective. -/
theorem dirac_injective : Function.Injective (dirac : α → FinDist α) :=
  StdSimplex.single_injective

/-- Pushing a Dirac distribution forward along `f` yields `FinDist.dirac (f x)`. -/
theorem map_dirac (f : α → β) (x : α) : map f (dirac x) = dirac (f x) :=
  StdSimplex.map_single x f

/-- Binding from a Dirac distribution evaluates the continuation at that point. -/
theorem bind_dirac (x : α) (f : α → FinDist β) : bind (dirac x) f = f x :=
  iConvexComb_single x f

/-- The expectation of `u` under `FinDist.dirac x` equals `u x`. -/
theorem expect_dirac (u : α → ℝ) (x : α) : expect u (dirac x) = u x :=
  iConvexComb_single x u

/-- Change-of-variables formula for expectation under pushforward `FinDist.map`. -/
theorem expect_map (u : β → ℝ) (f : α → β) (A : FinDist α) :
    expect u (map f A) = expect (u ∘ f) A :=
  iConvexComb_map A f u

/-- The expectation of a constant function equals that constant. -/
theorem expect_const (c : ℝ) (A : FinDist α) : expect (fun _ ↦ c) A = c :=
  iConvexComb_const A c

/-- Pointwise evaluation of a convex mixture `FinDist.mix`. -/
theorem mix_weights (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : FinDist α) (x : α) :
    (mix p hp0 hp1 A B).weights x = p * A.weights x + (1 - p) * B.weights x := by
  unfold mix convexCombPair
  simp only [StdSimplex.weights_sConvexComb, StdSimplex.weights_duple]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

/-- Mixing with weight `0` returns the second distribution. -/
@[simp]
theorem mix_zero {hp0 : (0 : ℝ) ≤ 0} {hp1 : (0 : ℝ) ≤ 1} (A B : FinDist α) :
    mix 0 hp0 hp1 A B = B := by
  ext x
  simp

/-- Mixing with weight `1` returns the first distribution. -/
@[simp]
theorem mix_one {hp0 : (0 : ℝ) ≤ 1} {hp1 : (1 : ℝ) ≤ 1} (A B : FinDist α) :
    mix 1 hp0 hp1 A B = A := by
  ext x
  simp

/-- Mixing a distribution with itself leaves it unchanged. -/
theorem mix_self (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : FinDist α) :
    mix p hp0 hp1 A A = A :=
  convexCombPair_same _ _ _

/-- Symmetry of convex mixtures: `p A + (1 - p) B = (1 - p) B + p A`. -/
theorem mix_comm (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : FinDist α) :
    mix p hp0 hp1 A B = mix (1 - p) (by linarith) (by linarith) B A := by
  ext x
  simp only [mix_weights]
  ring

/-- Pushing forward commutes with convex mixtures. -/
@[simp]
theorem map_mix (f : α → β) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : FinDist α) :
    map f (mix p hp0 hp1 A B) = mix p hp0 hp1 (map f A) (map f B) :=
  (StdSimplex.isAffineMap_map ℝ f).map_convexCombPair hp0 (sub_nonneg.mpr hp1)
    (add_sub_cancel p 1) A B

/-- Characterization of the support of a pushforward distribution. -/
theorem mem_support_map_iff {f : α → β} {A : FinDist α} {y : β} :
    y ∈ (map f A).weights.support ↔ ∃ x ∈ A.weights.support, f x = y := by
  classical
  simp only [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg A.nonneg,
    Finset.mem_image]

/-- Pointwise evaluation of `map f A` at `f x` when `f` is injective. -/
theorem map_weights_of_injective {f : α → β} (hf : Function.Injective f) (A : FinDist α) (x : α) :
    (map f A).weights (f x) = A.weights x := by
  simp only [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective hf]

/-- A point outside the range of `f` has zero mass under `map f A`. -/
theorem map_weights_of_notMem_range {f : α → β} (A : FinDist α) {y : β} (hy : y ∉ Set.range f) :
    (map f A).weights y = 0 := by
  simp only [StdSimplex.weights_map, Finsupp.mapDomain_of_notMem_range _ _ hy]

/-- Pointwise evaluation of `FinDist.bind` as a finite sum over `A.weights.support`. -/
theorem bind_weights (A : FinDist α) (f : α → FinDist β) (y : β) :
    (bind A f).weights y = ∑ x ∈ A.weights.support, A.weights x * (f x).weights y := by
  unfold bind iConvexComb
  simp only [StdSimplex.weights_sConvexComb, StdSimplex.weights_map]
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])]
  rw [Finsupp.sum_apply]
  rfl

/-- Monadic bind commutes with convex mixtures in its first argument. -/
@[simp]
theorem bind_mix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : FinDist α) (f : α → FinDist β) :
    bind (mix p hp0 hp1 A B) f = mix p hp0 hp1 (bind A f) (bind B f) := by
  ext y
  rw [mix_weights, bind_weights, bind_weights, bind_weights]
  have h1 : ∀ (D : FinDist α),
      ∑ x ∈ D.weights.support, D.weights x * (f x).weights y =
        D.weights.sum fun x w ↦ w * (f x).weights y := fun _ ↦ rfl
  rw [h1, h1, h1]
  have hmix_w : (mix p hp0 hp1 A B).weights = p • A.weights + (1 - p) • B.weights := by
    ext x
    simp
  rw [hmix_w, Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    Finsupp.sum_smul_index (fun _ ↦ zero_mul _), Finsupp.sum_smul_index (fun _ ↦ zero_mul _)]
  simp only [mul_assoc, ← Finsupp.mul_sum]

/-- Characterization of the support of a monadic bind `bind A f`. -/
theorem mem_support_bind_iff {A : FinDist α} {f : α → FinDist β} {y : β} :
    y ∈ (bind A f).weights.support ↔ ∃ x ∈ A.weights.support, y ∈ (f x).weights.support := by
  rw [Finsupp.mem_support_iff, bind_weights]
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    apply h
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hfx : (f x).weights y = 0 := by simpa [Finsupp.mem_support_iff] using hnone x hx
    simp [hfx]
  · rintro ⟨x, hxA, hxy⟩ hzero
    have hle : A.weights x * (f x).weights y ≤
        ∑ z ∈ A.weights.support, A.weights z * (f z).weights y :=
      Finset.single_le_sum (fun z _ ↦ mul_nonneg (A.weights_nonneg z) ((f z).weights_nonneg y)) hxA
    rw [hzero] at hle
    have hAx : 0 < A.weights x :=
      lt_of_le_of_ne (A.weights_nonneg x) (Ne.symm (Finsupp.mem_support_iff.mp hxA))
    have hfxy : 0 < (f x).weights y :=
      lt_of_le_of_ne ((f x).weights_nonneg y) (Ne.symm (Finsupp.mem_support_iff.mp hxy))
    linarith [mul_pos hAx hfxy]

/-- Expectation written explicitly as a finite sum over `A.weights.support`. -/
theorem expect_eq_sum_support (u : α → ℝ) (A : FinDist α) :
    expect u A = ∑ x ∈ A.weights.support, A.weights x * u x := by
  simp only [expect, iConvexComb_eq_sum, smul_eq_mul, Finsupp.sum]

/-- Expectation computed over any finset containing `A.weights.support`. -/
theorem expect_eq_sum_of_subset (u : α → ℝ) (A : FinDist α) {s : Finset α}
    (hs : A.weights.support ⊆ s) :
    expect u A = ∑ x ∈ s, A.weights x * u x := by
  rw [expect_eq_sum_support]
  refine Finset.sum_subset hs fun x _ hx ↦ ?_
  have hx0 : A.weights x = 0 := by simpa [Finsupp.mem_support_iff] using hx
  simp [hx0]

/-- Expectation is affine with respect to convex mixtures. -/
theorem expect_mix (u : α → ℝ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : FinDist α) :
    expect u (mix p hp0 hp1 A B) = p * expect u A + (1 - p) * expect u B := by
  have h := (StdSimplex.affineMapMk (R := ℝ) u).isAffineMap.map_convexCombPair
    hp0 (sub_nonneg.mpr hp1) (add_sub_cancel p 1) A B
  simpa [expect, mix, StdSimplex.affineMapMk_apply, convexCombPair_eq_sum, smul_eq_mul] using h

/-- Tower law for expectation under monadic composition `FinDist.bind`. -/
theorem expect_bind (u : β → ℝ) (A : FinDist α) (f : α → FinDist β) :
    expect u (bind A f) = expect (fun x ↦ expect u (f x)) A :=
  (iConvexComb_assoc A f u).symm

/-- Linearity of expectation with respect to pointwise addition. -/
theorem expect_add (u v : α → ℝ) (A : FinDist α) :
    expect (fun x ↦ u x + v x) A = expect u A + expect v A := by
  simp only [expect_eq_sum_support, mul_add, Finset.sum_add_distrib]

/-- Linearity of expectation with respect to pointwise subtraction. -/
theorem expect_sub (u v : α → ℝ) (A : FinDist α) :
    expect (fun x ↦ u x - v x) A = expect u A - expect v A := by
  simp only [expect_eq_sum_support, mul_sub, Finset.sum_sub_distrib]

/-- Homogeneity of expectation with respect to scalar multiplication. -/
theorem expect_const_mul (c : ℝ) (u : α → ℝ) (A : FinDist α) :
    expect (fun x ↦ c * u x) A = c * expect u A := by
  simp only [expect_eq_sum_support, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Monotonicity of expectation on the support of `A`. -/
theorem expect_mono_on {u v : α → ℝ} {A : FinDist α} (h : ∀ x ∈ A.weights.support, u x ≤ v x) :
    expect u A ≤ expect v A := by
  rw [expect_eq_sum_support, expect_eq_sum_support]
  exact Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (h x hx) (A.weights_nonneg x)

/-- Global monotonicity of expectation. -/
theorem expect_mono {u v : α → ℝ} {A : FinDist α} (h : ∀ x, u x ≤ v x) :
    expect u A ≤ expect v A :=
  expect_mono_on fun x _ ↦ h x

end Basic

end FinDist

/-! ### Preference Relations, vNM Rationality Axioms, and Mixture Affinity -/

section Preferences

variable {α : Type*}

/-- Strict preference induced by a weak preference relation: `A ≻ B` iff `A ≿ B` and `¬(B ≿ A)`. -/
abbrev StrictPref (pref : FinDist α → FinDist α → Prop) (A B : FinDist α) : Prop :=
  StrictPart pref A B

/-- Indifference induced by a weak preference relation: `A ~ B` iff `A ≿ B` and `B ≿ A`. -/
abbrev Indiff (pref : FinDist α → FinDist α → Prop) (A B : FinDist α) : Prop :=
  AntisymmRel pref A B

/-- Characterization of `StrictPref pref A B` as `pref A B ∧ ¬ pref B A`. -/
theorem strictPref_iff (pref : FinDist α → FinDist α → Prop) (A B : FinDist α) :
    StrictPref pref A B ↔ pref A B ∧ ¬ pref B A :=
  Order.strictPart_iff

/-- Characterization of `Indiff pref A B` as `pref A B ∧ pref B A`. -/
theorem indiff_iff (pref : FinDist α → FinDist α → Prop) (A B : FinDist α) :
    Indiff pref A B ↔ pref A B ∧ pref B A :=
  Iff.rfl

/-- Axiom 1 (Completeness): every pair of distributions is comparable. -/
def IsCompletePref (pref : FinDist α → FinDist α → Prop) : Prop :=
  ∀ A B, pref A B ∨ pref B A

/-- Definitional unfolding of `IsCompletePref`. -/
theorem isCompletePref_def (pref : FinDist α → FinDist α → Prop) :
    IsCompletePref pref = (∀ A B, pref A B ∨ pref B A) := by
  unfold IsCompletePref; rfl

/-- Characterization of `IsCompletePref`. -/
@[simp]
theorem isCompletePref_iff (pref : FinDist α → FinDist α → Prop) :
    IsCompletePref pref ↔ ∀ A B, pref A B ∨ pref B A :=
  Iff.rfl

/-- Completeness implies reflexivity of weak preference. -/
theorem IsCompletePref.refl {pref : FinDist α → FinDist α → Prop}
    (hc : IsCompletePref pref) (A : FinDist α) : pref A A :=
  (hc A A).elim id id

/-- Axiom 2 (Transitivity): weak preference is transitive. -/
def IsTransitivePref (pref : FinDist α → FinDist α → Prop) : Prop :=
  ∀ A B C, pref A B → pref B C → pref A C

/-- Definitional unfolding of `IsTransitivePref`. -/
theorem isTransitivePref_def (pref : FinDist α → FinDist α → Prop) :
    IsTransitivePref pref = (∀ A B C, pref A B → pref B C → pref A C) := by
  unfold IsTransitivePref; rfl

/-- Characterization of `IsTransitivePref`. -/
@[simp]
theorem isTransitivePref_iff (pref : FinDist α → FinDist α → Prop) :
    IsTransitivePref pref ↔ ∀ A B C, pref A B → pref B C → pref A C :=
  Iff.rfl

/-- Axiom 3 (Independence), realized by `GameTheory.IsIndependentPref`. -/
abbrev IsIndependentPref (pref : FinDist α → FinDist α → Prop) : Prop :=
  GameTheory.IsIndependentPref pref

/-- Axiom 4 (Continuity), realized by `GameTheory.IsContinuousPref`. -/
abbrev IsContinuousPref (pref : FinDist α → FinDist α → Prop) : Prop :=
  GameTheory.IsContinuousPref pref

/-- The four vNM rationality axioms, realized by `GameTheory.IsVNMPreference`. -/
abbrev IsVNMPreference (pref : FinDist α → FinDist α → Prop) : Prop :=
  GameTheory.IsVNMPreference pref

/-- Utility representation of a preference relation, realized by `Order.RepresentsPreference`. -/
abbrev RepresentsPref (pref : FinDist α → FinDist α → Prop) (u : FinDist α → ℝ) : Prop :=
  RepresentsPreference pref u

/-- Mixture affinity of a utility functional, realized by `Convexity.IsAffineMap ℝ`. -/
abbrev IsMixtureAffine (u : FinDist α → ℝ) : Prop :=
  IsAffineMap ℝ u

/-- Strategic equivalence of utilities, realized by `GameTheory.StrategicallyEquivalent`. -/
abbrev StrategicallyEquivalent (u₁ u₂ : FinDist α → ℝ) : Prop :=
  GameTheory.StrategicallyEquivalent u₁ u₂

/-- Equivalence between `IsVNMPreference` and the explicit four-axiom conjunction. -/
theorem isVNMPreference_iff_four_axioms (pref : FinDist α → FinDist α → Prop) :
    IsVNMPreference pref ↔
      IsCompletePref pref ∧ IsTransitivePref pref ∧
        IsIndependentPref pref ∧ IsContinuousPref pref := by
  dsimp only [IsVNMPreference, IsIndependentPref, IsContinuousPref]
  rw [GameTheory.isVNMPreference_iff, Order.isPreferenceRel_iff, isCompletePref_iff,
    isTransitivePref_iff, and_assoc]

/-- Every expectation functional `FinDist.expect f` is mixture-affine. -/
theorem isMixtureAffine_expect (f : α → ℝ) : IsMixtureAffine (FinDist.expect f) :=
  (StdSimplex.affineMapMk (R := ℝ) f).isAffineMap

/-- A functional on `FinDist α` is mixture-affine iff it preserves all binary mixtures. -/
theorem isMixtureAffine_iff_binary {u : FinDist α → ℝ} :
    IsMixtureAffine u ↔
      ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : FinDist α),
        u (FinDist.mix p hp0 hp1 A B) = p * u A + (1 - p) * u B :=
  GameTheory.isAffineMap_iff_map_convexCombPair

/-- Every mixture-affine functional on `FinDist α` equals the expectation of its Dirac values. -/
theorem isMixtureAffine_iff_eq_expect {u : FinDist α → ℝ} :
    IsMixtureAffine u ↔
      ∀ A : FinDist α, u A = FinDist.expect (fun x ↦ u (FinDist.dirac x)) A :=
  GameTheory.isAffineMap_stdSimplex_iff_eq_iConvexComb

end Preferences

/-! ### Histories, Discounted Return, and Temporal γ-Indifference -/

section Histories

variable {T : Type*}

/-- Prepend a single transition `t` to every history sampled from `A`. -/
noncomputable def prependTrans (t : T) (A : FinDist (List T)) : FinDist (List T) :=
  FinDist.map (fun h ↦ t :: h) A

/-- Definitional unfolding of `prependTrans`. -/
theorem prependTrans_def (t : T) (A : FinDist (List T)) :
    prependTrans t A = FinDist.map (fun h ↦ t :: h) A := by
  unfold prependTrans; rfl

/-- Prepending `t` to a Dirac history yields `FinDist.dirac (t :: h)`. -/
@[simp]
theorem prependTrans_dirac (t : T) (h : List T) :
    prependTrans t (FinDist.dirac h) = FinDist.dirac (t :: h) := by
  simp [prependTrans_def]

/-- Prepending a transition commutes with convex mixtures. -/
@[simp]
theorem prependTrans_mix (t : T) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : FinDist (List T)) :
    prependTrans t (FinDist.mix p hp0 hp1 A B) =
      FinDist.mix p hp0 hp1 (prependTrans t A) (prependTrans t B) := by
  rw [prependTrans_def, FinDist.map_mix, prependTrans_def, prependTrans_def]

/-- Expectation under a transition-prepended distribution. -/
theorem expect_prependTrans (u : List T → ℝ) (t : T) (A : FinDist (List T)) :
    FinDist.expect u (prependTrans t A) = FinDist.expect (fun h ↦ u (t :: h)) A := by
  rw [prependTrans_def]
  exact iConvexComb_map A (fun h ↦ t :: h) u

/-- Prepend a history prefix `h₁` to every history sampled from `A`. -/
noncomputable def prependHist (h₁ : List T) (A : FinDist (List T)) : FinDist (List T) :=
  FinDist.map (fun h₂ ↦ h₁ ++ h₂) A

/-- Definitional unfolding of `prependHist`. -/
theorem prependHist_def (h₁ : List T) (A : FinDist (List T)) :
    prependHist h₁ A = FinDist.map (fun h₂ ↦ h₁ ++ h₂) A := by
  unfold prependHist; rfl

/-- Prepending the empty history leaves a distribution unchanged. -/
@[simp]
theorem prependHist_nil (A : FinDist (List T)) : prependHist [] A = A := by
  rw [prependHist_def]
  exact StdSimplex.map_id A

/-- Prepending `t :: h₁` is prepending `h₁` followed by prepending `t`. -/
@[simp]
theorem prependHist_cons (t : T) (h₁ : List T) (A : FinDist (List T)) :
    prependHist (t :: h₁) A = prependTrans t (prependHist h₁ A) := by
  rw [prependHist_def, prependTrans_def, prependHist_def]
  exact (StdSimplex.map_map A (fun h₂ ↦ h₁ ++ h₂) (fun h ↦ t :: h)).symm

/-- Associativity of prepending concatenated history prefixes. -/
theorem prependHist_append (h₁ h₂ : List T) (A : FinDist (List T)) :
    prependHist (h₁ ++ h₂) A = prependHist h₁ (prependHist h₂ A) := by
  rw [prependHist_def, prependHist_def, prependHist_def]
  dsimp only [FinDist.map]
  rw [StdSimplex.map_map]
  simp [List.append_assoc]

/-- Prepending `h₁` to a Dirac history yields `FinDist.dirac (h₁ ++ h₂)`. -/
@[simp]
theorem prependHist_dirac (h₁ h₂ : List T) :
    prependHist h₁ (FinDist.dirac h₂) = FinDist.dirac (h₁ ++ h₂) := by
  simp [prependHist_def]

/-- Prepending a history prefix commutes with convex mixtures. -/
@[simp]
theorem prependHist_mix (h₁ : List T) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : FinDist (List T)) :
    prependHist h₁ (FinDist.mix p hp0 hp1 A B) =
      FinDist.mix p hp0 hp1 (prependHist h₁ A) (prependHist h₁ B) := by
  rw [prependHist_def, FinDist.map_mix, prependHist_def, prependHist_def]

/-- Expectation under a prefix-prepended distribution. -/
theorem expect_prependHist (u : List T → ℝ) (h₁ : List T) (A : FinDist (List T)) :
    FinDist.expect u (prependHist h₁ A) = FinDist.expect (fun h₂ ↦ u (h₁ ++ h₂)) A := by
  rw [prependHist_def]
  exact iConvexComb_map A (fun h₂ ↦ h₁ ++ h₂) u

/-- Cumulative transition-dependent discounted return along a finite history. -/
def discountedReturn (r γ : T → ℝ) : List T → ℝ
  | [] => 0
  | t :: h => r t + γ t * discountedReturn r γ h

/-- Discounted return of the empty history is `0`. -/
@[simp]
theorem discountedReturn_nil (r γ : T → ℝ) : discountedReturn r γ [] = 0 := by
  conv_lhs => unfold discountedReturn

/-- Recursive decomposition of discounted return on a cons history. -/
@[simp]
theorem discountedReturn_cons (r γ : T → ℝ) (t : T) (h : List T) :
    discountedReturn r γ (t :: h) = r t + γ t * discountedReturn r γ h := by
  conv_lhs => unfold discountedReturn

/-- Discounted return of a single transition `[t]` equals `r t`. -/
@[simp 1100]
theorem discountedReturn_singleton (r γ : T → ℝ) (t : T) :
    discountedReturn r γ [t] = r t := by
  simp

/-- When the discount factor is identically `1`, discounted return is additive under history
concatenation. -/
theorem discountedReturn_append_of_const_one (r : T → ℝ) (h₁ h₂ : List T) :
    discountedReturn r (fun _ ↦ 1) (h₁ ++ h₂) =
      discountedReturn r (fun _ ↦ 1) h₁ + discountedReturn r (fun _ ↦ 1) h₂ := by
  induction h₁ with
  | nil => simp
  | cons t h₁' ih =>
    simp only [List.cons_append, discountedReturn_cons, one_mul, ih]
    ring

/-- The pre-discounted step reward at index `i` of a finite history `h`. -/
def prediscountedStepReward (r γ : T → ℝ) (h : List T) (i : Fin h.length) : ℝ :=
  (∏ j : Fin i.1, γ (h.get (j.castLT (lt_trans j.2 i.2)))) * r (h.get i)

/-- Cumulative discounted return equals the sum of pre-discounted step rewards. -/
theorem discountedReturn_eq_sum_prediscountedStepReward (r γ : T → ℝ) (h : List T) :
    discountedReturn r γ h = ∑ i : Fin h.length, prediscountedStepReward r γ h i := by
  induction h with
  | nil => simp
  | cons t hs ih =>
    rw [discountedReturn_cons, ih]
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    have h0 : prediscountedStepReward r γ (t :: hs) 0 = r t := by
      rw [prediscountedStepReward]
      have huniv : (Finset.univ : Finset (Fin (0 : Fin (t :: hs).length).1)) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun j _ ↦ by
          have hj := j.2
          simp at hj
      rw [huniv, Finset.prod_empty, one_mul]
      rfl
    have hsucc : ∀ k : Fin hs.length,
        prediscountedStepReward r γ (t :: hs) k.succ =
          γ t * prediscountedStepReward r γ hs k := by
      intro k
      simp only [prediscountedStepReward]
      have hprod : (∏ j : Fin (k.succ : ℕ),
          γ ((t :: hs).get (j.castLT (lt_trans j.2 k.succ.2)))) =
          γ t * ∏ j : Fin k.1, γ (hs.get (j.castLT (lt_trans j.2 k.2))) := by
        have hcast :
            (∏ j : Fin (k.succ : ℕ),
              γ ((t :: hs).get (j.castLT (lt_trans j.2 k.succ.2)))) =
            ∏ j : Fin (k.1 + 1),
              γ ((t :: hs).get (j.castLT (lt_trans j.2 (Nat.succ_lt_succ k.2)))) := rfl
        rw [hcast, Fin.prod_univ_succ]
        congr 1
      have hget : (t :: hs).get k.succ = hs.get k := rfl
      rw [hprod, hget, mul_assoc]
    rw [h0]
    congr 1
    simp_rw [hsucc, ← Finset.mul_sum]

/-- Helper weight bound: `0 ≤ 1 / (g + 1)` whenever `0 ≤ g`. -/
lemma inv_add_one_nonneg {g : ℝ} (hg : 0 ≤ g) : 0 ≤ 1 / (g + 1) :=
  div_nonneg zero_le_one (by linarith)

/-- Helper weight bound: `1 / (g + 1) ≤ 1` whenever `0 ≤ g`. -/
lemma inv_add_one_le_one {g : ℝ} (hg : 0 ≤ g) : 1 / (g + 1) ≤ 1 := by
  rw [div_le_one (by linarith)]
  linarith

/-- Complementary mixture weight identity `1 - 1 / (g + 1) = g / (g + 1)` for `0 ≤ g`. -/
lemma one_sub_inv_add_one (g : ℝ) (hg : 0 ≤ g) : 1 - 1 / (g + 1) = g / (g + 1) := by
  have hpos : g + 1 ≠ 0 := by linarith
  rw [one_sub_div hpos, add_sub_cancel_right]

/-- Temporal `γ`-Indifference axiom (Axiom 5, Section 4): prepending a transition `t` scales
preference differences by the transition-dependent discount factor `γ t ≥ 0`. -/
def IsTemporalGammaIndifferent (pref : FinDist (List T) → FinDist (List T) → Prop)
    (γ : T → ℝ) (hγ : ∀ t, 0 ≤ γ t) : Prop :=
  ∀ (A B : FinDist (List T)) (t : T),
    Indiff pref
      (FinDist.mix (1 / (γ t + 1)) (inv_add_one_nonneg (hγ t))
        (inv_add_one_le_one (hγ t)) (prependTrans t A) B)
      (FinDist.mix (1 / (γ t + 1)) (inv_add_one_nonneg (hγ t))
        (inv_add_one_le_one (hγ t)) (prependTrans t B) A)

/-- Definitional unfolding of `IsTemporalGammaIndifferent`. -/
theorem isTemporalGammaIndifferent_def (pref : FinDist (List T) → FinDist (List T) → Prop)
    (γ : T → ℝ) (hγ : ∀ t, 0 ≤ γ t) :
    IsTemporalGammaIndifferent pref γ hγ =
      (∀ (A B : FinDist (List T)) (t : T),
        Indiff pref
          (FinDist.mix (1 / (γ t + 1)) (inv_add_one_nonneg (hγ t))
            (inv_add_one_le_one (hγ t)) (prependTrans t A) B)
          (FinDist.mix (1 / (γ t + 1)) (inv_add_one_nonneg (hγ t))
            (inv_add_one_le_one (hγ t)) (prependTrans t B) A)) := by
  unfold IsTemporalGammaIndifferent; rfl

/-- Characterization of `IsTemporalGammaIndifferent`. -/
@[simp]
theorem isTemporalGammaIndifferent_iff (pref : FinDist (List T) → FinDist (List T) → Prop)
    (γ : T → ℝ) (hγ : ∀ t, 0 ≤ γ t) :
    IsTemporalGammaIndifferent pref γ hγ ↔
      ∀ (A B : FinDist (List T)) (t : T),
        Indiff pref
          (FinDist.mix (1 / (γ t + 1)) (inv_add_one_nonneg (hγ t))
            (inv_add_one_le_one (hγ t)) (prependTrans t A) B)
          (FinDist.mix (1 / (γ t + 1)) (inv_add_one_nonneg (hγ t))
            (inv_add_one_le_one (hγ t)) (prependTrans t B) A) :=
  Iff.rfl

end Histories

/-! ### Environments, Policies, Induced Distributions, and Objective Goals -/

section EnvironmentsPolicies

/-- A stochastic environment mapping a history of observation-action pairs to a distribution over
next observations. -/
abbrev Environment (O A : Type*) : Type _ := List (O × A) → FinDist O

/-- A stochastic history-dependent policy mapping a history and current observation to a
distribution over actions. -/
abbrev Policy (O A : Type*) : Type _ := List (O × A) → O → FinDist A

variable {O A : Type*}

/-- The `n`-step history distribution `D^π_n` induced by environment `e` and policy `π`. -/
noncomputable def inducedHistDist (e : Environment O A) (π : Policy O A) :
    ℕ → FinDist (List (O × A))
  | 0 => FinDist.dirac []
  | n + 1 =>
    FinDist.bind (inducedHistDist e π n)
      (fun h ↦ FinDist.bind (e h) (fun o ↦ FinDist.map (fun a ↦ h ++ [(o, a)]) (π h o)))

/-- At horizon `0`, the induced history distribution is `FinDist.dirac []`. -/
@[simp]
theorem inducedHistDist_zero (e : Environment O A) (π : Policy O A) :
    inducedHistDist e π 0 = FinDist.dirac [] := by
  conv_lhs => unfold inducedHistDist

/-- One-step inductive unfolding of `inducedHistDist`. -/
theorem inducedHistDist_succ (e : Environment O A) (π : Policy O A) (n : ℕ) :
    inducedHistDist e π (n + 1) =
      FinDist.bind (inducedHistDist e π n)
        (fun h ↦ FinDist.bind (e h) (fun o ↦ FinDist.map (fun a ↦ h ++ [(o, a)]) (π h o))) := by
  conv_lhs => unfold inducedHistDist

/-- Every history in the support of `inducedHistDist e π n` has length `n`. -/
theorem length_eq_of_mem_support_inducedHistDist {e : Environment O A} {π : Policy O A}
    {n : ℕ} {h : List (O × A)} (hm : h ∈ (inducedHistDist e π n).weights.support) :
    h.length = n := by
  induction n generalizing h with
  | zero =>
    rw [inducedHistDist_zero] at hm
    have hnil : h = [] := by simpa [FinDist.dirac] using hm
    simp [hnil]
  | succ k ih =>
    rw [inducedHistDist_succ, FinDist.mem_support_bind_iff] at hm
    rcases hm with ⟨h₀, hh₀, ho⟩
    rw [FinDist.mem_support_bind_iff] at ho
    rcases ho with ⟨o, _, ha⟩
    rw [FinDist.mem_support_map_iff] at ha
    rcases ha with ⟨a, _, rfl⟩
    simp [ih hh₀]

/-- The product of environment and policy transition probabilities along a history `h`. -/
noncomputable def histTrajectoryProb (e : Environment O A) (π : Policy O A)
    (h : List (O × A)) : ℝ :=
  ∏ i : Fin h.length,
    (e (h.take i.1)).weights (h.get i).1 * (π (h.take i.1) (h.get i).1).weights (h.get i).2

/-- On the empty history, `histTrajectoryProb` equals `1`. -/
@[simp]
theorem histTrajectoryProb_nil (e : Environment O A) (π : Policy O A) :
    histTrajectoryProb e π [] = 1 := by
  simp [histTrajectoryProb]

/-- Appending a single transition `(o, a)` multiplies `histTrajectoryProb` by
`(e h).weights o * (π h o).weights a`. -/
theorem histTrajectoryProb_append_singleton (e : Environment O A) (π : Policy O A)
    (h : List (O × A)) (o : O) (a : A) :
    histTrajectoryProb e π (h ++ [(o, a)]) =
      histTrajectoryProb e π h * ((e h).weights o * (π h o).weights a) := by
  unfold histTrajectoryProb
  have hlen : (h ++ [(o, a)]).length = h.length + 1 := by simp
  have hprod :
      (∏ i : Fin (h ++ [(o, a)]).length,
        (e ((h ++ [(o, a)]).take i.1)).weights ((h ++ [(o, a)]).get i).1 *
          (π ((h ++ [(o, a)]).take i.1) ((h ++ [(o, a)]).get i).1).weights
            ((h ++ [(o, a)]).get i).2) =
      ∏ i : Fin (h.length + 1),
        (e ((h ++ [(o, a)]).take i.1)).weights ((h ++ [(o, a)]).get (i.cast hlen.symm)).1 *
          (π ((h ++ [(o, a)]).take i.1) ((h ++ [(o, a)]).get (i.cast hlen.symm)).1).weights
            ((h ++ [(o, a)]).get (i.cast hlen.symm)).2 := by
    refine Fintype.prod_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun i ↦ ?_
    rfl
  rw [hprod, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj_le : j.1 ≤ h.length := j.2.le
    have htake : (h ++ [(o, a)]).take (Fin.castSucc j).1 = h.take j.1 :=
      List.take_append_of_le_length hj_le
    have hget : (h ++ [(o, a)]).get ((Fin.castSucc j).cast hlen.symm) = h.get j := by
      simp [List.get_eq_getElem, List.getElem_append_left j.2]
    rw [htake, hget]
  · have htake : (h ++ [(o, a)]).take (Fin.last h.length).1 = h := by simp
    have hget : (h ++ [(o, a)]).get ((Fin.last h.length).cast hlen.symm) = (o, a) := by
      simp [List.get_eq_getElem]
    rw [htake, hget]

private lemma append_singleton_inj_right {α : Type*} (h : List α) :
    Function.Injective (fun x : α ↦ h ++ [x]) :=
  fun _ _ heq ↦ by simpa using heq

private lemma one_step_bind_weights (e : Environment O A) (π : Policy O A)
    (h' h₀ : List (O × A)) (o : O) (a : A) [Decidable (h' = h₀)] :
    (FinDist.bind (e h')
      (fun o' ↦ FinDist.map (fun a' ↦ h' ++ [(o', a')]) (π h' o'))).weights (h₀ ++ [(o, a)]) =
      if h' = h₀ then (e h₀).weights o * (π h₀ o).weights a else 0 := by
  classical
  split_ifs with heq
  · subst heq
    rw [FinDist.bind_weights]
    by_cases ho : o ∈ (e h').weights.support
    · rw [Finset.sum_eq_single o]
      · congr 1
        have hinj : Function.Injective (fun a' : A ↦ h' ++ [(o, a')]) :=
          fun _ _ ha ↦ (Prod.mk.inj (append_singleton_inj_right h' ha)).2
        exact FinDist.map_weights_of_injective hinj (π h' o) a
      · intro o' _ ho'
        have hnot2 : h' ++ [(o, a)] ∉ Set.range (fun a' : A ↦ h' ++ [(o', a')]) := by
          rintro ⟨a', ha'⟩
          have hpair : (o', a') = (o, a) := by simpa using ha'
          exact ho' (Prod.mk.inj hpair).1
        rw [FinDist.map_weights_of_notMem_range _ hnot2, mul_zero]
      · intro hno
        exact absurd ho hno
    · have heo : (e h').weights o = 0 := by simpa [Finsupp.mem_support_iff] using ho
      rw [heo, zero_mul]
      refine Finset.sum_eq_zero fun o' ho' ↦ ?_
      have ho'_ne : o' ≠ o := fun heq' ↦ ho (heq' ▸ ho')
      have hnot2 : h' ++ [(o, a)] ∉ Set.range (fun a' : A ↦ h' ++ [(o', a')]) := by
        rintro ⟨a', ha'⟩
        have hpair : (o', a') = (o, a) := by simpa using ha'
        exact ho'_ne (Prod.mk.inj hpair).1
      rw [FinDist.map_weights_of_notMem_range _ hnot2, mul_zero]
  · rw [FinDist.bind_weights]
    refine Finset.sum_eq_zero fun o' _ ↦ ?_
    have hnot : h₀ ++ [(o, a)] ∉ Set.range (fun a' : A ↦ h' ++ [(o', a')]) := by
      rintro ⟨a', ha'⟩
      have heq' : h' = h₀ := List.append_inj_left' ha' rfl
      exact heq heq'
    rw [FinDist.map_weights_of_notMem_range _ hnot, mul_zero]

/-- Explicit product formula for the probability `D^π_n(h)` of any length-`n` history `h`. -/
theorem inducedHistDist_apply (e : Environment O A) (π : Policy O A) (n : ℕ) (h : List (O × A)) :
    (inducedHistDist e π n).weights h =
      if h.length = n then
        ∏ i : Fin h.length,
          (e (h.take i.1)).weights (h.get i).1 * (π (h.take i.1) (h.get i).1).weights (h.get i).2
      else 0 := by
  classical
  change (inducedHistDist e π n).weights h = if h.length = n then histTrajectoryProb e π h else 0
  induction n generalizing h with
  | zero =>
    rw [inducedHistDist_zero]
    split_ifs with hlen
    · have hnil : h = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp [FinDist.dirac]
    · have hne : ([] : List (O × A)) ≠ h := fun heq ↦ hlen (by subst heq; rfl)
      simp [FinDist.dirac, hne]
  | succ k ih =>
    split_ifs with hlen
    · have hne_nil : h ≠ [] := by
        intro hnil
        rw [hnil, List.length_nil] at hlen
        exact Nat.zero_ne_add_one k hlen
      have hsplit : h.dropLast ++ [h.getLast hne_nil] = h := List.dropLast_append_getLast hne_nil
      set h₀ := h.dropLast
      set oa := h.getLast hne_nil
      obtain ⟨o, a⟩ := oa
      have h₀_len : h₀.length = k := by
        have := congr_arg List.length hsplit
        simp only [List.length_append, List.length_singleton, hlen] at this
        omega
      rw [← hsplit, inducedHistDist_succ, FinDist.bind_weights]
      simp_rw [one_step_bind_weights]
      by_cases hh₀ : h₀ ∈ (inducedHistDist e π k).weights.support
      · rw [Finset.sum_eq_single h₀]
        · simp only [↓reduceIte]
          rw [ih h₀]
          split_ifs
          exact (histTrajectoryProb_append_singleton e π h₀ o a).symm
        · intro h' _ hne
          split_ifs with heq
          · exact absurd heq hne
          · exact mul_zero _
        · intro hno
          exact absurd hh₀ hno
      · have hzero : (inducedHistDist e π k).weights h₀ = 0 := by
          simpa [Finsupp.mem_support_iff] using hh₀
        have hprob0 : histTrajectoryProb e π h₀ = 0 := by
          have := ih h₀
          split_ifs at this
          linarith
        rw [histTrajectoryProb_append_singleton, hprob0, zero_mul]
        refine Finset.sum_eq_zero fun h' hh' ↦ ?_
        have hne : h' ≠ h₀ := fun heq ↦ hh₀ (heq ▸ hh')
        split_ifs with heq
        · exact absurd heq hne
        · exact mul_zero _
    · by_contra hne
      have hmem : h ∈ (inducedHistDist e π (k + 1)).weights.support :=
        Finsupp.mem_support_iff.mpr hne
      exact hlen (length_eq_of_mem_support_inducedHistDist hmem)

/-- Expected `n`-step cumulative discounted return `V^π_n` of policy `π` in environment `e`. -/
noncomputable def nStepValue (e : Environment O A) (π : Policy O A) (r γ : O × A → ℝ)
    (n : ℕ) : ℝ :=
  FinDist.expect (discountedReturn r γ) (inducedHistDist e π n)

/-- Definitional unfolding of `nStepValue`. -/
theorem nStepValue_def (e : Environment O A) (π : Policy O A) (r γ : O × A → ℝ) (n : ℕ) :
    nStepValue e π r γ n = FinDist.expect (discountedReturn r γ) (inducedHistDist e π n) := by
  unfold nStepValue; rfl

/-- At horizon `0`, the `n`-step value of any policy is `0`. -/
@[simp]
theorem nStepValue_zero (e : Environment O A) (π : Policy O A) (r γ : O × A → ℝ) :
    nStepValue e π r γ 0 = 0 := by
  simp [nStepValue_def]

/-- Policy preference under a goal preference relation `pref`: `π₁ ≿_g π₂` iff eventually
`D^{π₁}_n ≿ D^{π₂}_n`. -/
def PolicyPrefGoal (pref : FinDist (List (O × A)) → FinDist (List (O × A)) → Prop)
    (e : Environment O A) (π₁ π₂ : Policy O A) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, pref (inducedHistDist e π₁ n) (inducedHistDist e π₂ n)

/-- Definitional unfolding of `PolicyPrefGoal`. -/
theorem policyPrefGoal_def (pref : FinDist (List (O × A)) → FinDist (List (O × A)) → Prop)
    (e : Environment O A) (π₁ π₂ : Policy O A) :
    PolicyPrefGoal pref e π₁ π₂ =
      (∃ N : ℕ, ∀ n ≥ N, pref (inducedHistDist e π₁ n) (inducedHistDist e π₂ n)) := by
  unfold PolicyPrefGoal; rfl

/-- Characterization of `PolicyPrefGoal`. -/
@[simp]
theorem policyPrefGoal_iff (pref : FinDist (List (O × A)) → FinDist (List (O × A)) → Prop)
    (e : Environment O A) (π₁ π₂ : Policy O A) :
    PolicyPrefGoal pref e π₁ π₂ ↔
      ∃ N : ℕ, ∀ n ≥ N, pref (inducedHistDist e π₁ n) (inducedHistDist e π₂ n) :=
  Iff.rfl

/-- Policy preference induced by reward `r` and discount `γ`: `π₁ ≿_r π₂` iff eventually
`V^{π₁}_n ≥ V^{π₂}_n`. -/
def PolicyPrefReward (e : Environment O A) (r γ : O × A → ℝ) (π₁ π₂ : Policy O A) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, nStepValue e π₂ r γ n ≤ nStepValue e π₁ r γ n

/-- Definitional unfolding of `PolicyPrefReward`. -/
theorem policyPrefReward_def (e : Environment O A) (r γ : O × A → ℝ) (π₁ π₂ : Policy O A) :
    PolicyPrefReward e r γ π₁ π₂ =
      (∃ N : ℕ, ∀ n ≥ N, nStepValue e π₂ r γ n ≤ nStepValue e π₁ r γ n) := by
  unfold PolicyPrefReward; rfl

/-- Characterization of `PolicyPrefReward`. -/
@[simp]
theorem policyPrefReward_iff (e : Environment O A) (r γ : O × A → ℝ) (π₁ π₂ : Policy O A) :
    PolicyPrefReward e r γ π₁ π₂ ↔
      ∃ N : ℕ, ∀ n ≥ N, nStepValue e π₂ r γ n ≤ nStepValue e π₁ r γ n :=
  Iff.rfl

/-- The Markov reward hypothesis: there exist Markov `r` and `γ : O × A → [0, 1]` whose induced
policy ordering matches `PolicyPrefGoal pref` in every environment. -/
def RewardHypothesisHolds (pref : FinDist (List (O × A)) → FinDist (List (O × A)) → Prop) :
    Prop :=
  ∃ (r γ : O × A → ℝ), (∀ t, 0 ≤ γ t ∧ γ t ≤ 1) ∧
    ∀ (e : Environment O A) (π₁ π₂ : Policy O A),
      PolicyPrefGoal pref e π₁ π₂ ↔ PolicyPrefReward e r γ π₁ π₂

/-- Definitional unfolding of `RewardHypothesisHolds`. -/
theorem rewardHypothesisHolds_def
    (pref : FinDist (List (O × A)) → FinDist (List (O × A)) → Prop) :
    RewardHypothesisHolds pref =
      (∃ (r γ : O × A → ℝ), (∀ t, 0 ≤ γ t ∧ γ t ≤ 1) ∧
        ∀ (e : Environment O A) (π₁ π₂ : Policy O A),
          PolicyPrefGoal pref e π₁ π₂ ↔ PolicyPrefReward e r γ π₁ π₂) := by
  unfold RewardHypothesisHolds; rfl

/-- Characterization of `RewardHypothesisHolds`. -/
@[simp]
theorem rewardHypothesisHolds_iff
    (pref : FinDist (List (O × A)) → FinDist (List (O × A)) → Prop) :
    RewardHypothesisHolds pref ↔
      ∃ (r γ : O × A → ℝ), (∀ t, 0 ≤ γ t ∧ γ t ≤ 1) ∧
        ∀ (e : Environment O A) (π₁ π₂ : Policy O A),
          PolicyPrefGoal pref e π₁ π₂ ↔ PolicyPrefReward e r γ π₁ π₂ :=
  Iff.rfl

/-- Weak objective-goal policy preference over designer observation distributions `D π n`. -/
def ObjectivePolicyPrefGoal {Obs Pol : Type*}
    (pref : FinDist (List Obs) → FinDist (List Obs) → Prop)
    (D : Pol → ℕ → FinDist (List Obs)) (π₁ π₂ : Pol) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, pref (D π₁ n) (D π₂ n)

/-- Definitional unfolding of `ObjectivePolicyPrefGoal`. -/
theorem objectivePolicyPrefGoal_def {Obs Pol : Type*}
    (pref : FinDist (List Obs) → FinDist (List Obs) → Prop)
    (D : Pol → ℕ → FinDist (List Obs)) (π₁ π₂ : Pol) :
    ObjectivePolicyPrefGoal pref D π₁ π₂ = (∃ N : ℕ, ∀ n ≥ N, pref (D π₁ n) (D π₂ n)) := by
  unfold ObjectivePolicyPrefGoal; rfl

/-- Characterization of `ObjectivePolicyPrefGoal`. -/
@[simp]
theorem objectivePolicyPrefGoal_iff {Obs Pol : Type*}
    (pref : FinDist (List Obs) → FinDist (List Obs) → Prop)
    (D : Pol → ℕ → FinDist (List Obs)) (π₁ π₂ : Pol) :
    ObjectivePolicyPrefGoal pref D π₁ π₂ ↔ ∃ N : ℕ, ∀ n ≥ N, pref (D π₁ n) (D π₂ n) :=
  Iff.rfl

/-- Expected `n`-step discounted return of policy `π` under designer observation distributions
`D π n`. -/
noncomputable def objectiveNStepValue {Obs Pol : Type*} (D : Pol → ℕ → FinDist (List Obs))
    (r γ : Obs → ℝ) (π : Pol) (n : ℕ) : ℝ :=
  FinDist.expect (discountedReturn r γ) (D π n)

/-- Definitional unfolding of `objectiveNStepValue`. -/
theorem objectiveNStepValue_def {Obs Pol : Type*} (D : Pol → ℕ → FinDist (List Obs))
    (r γ : Obs → ℝ) (π : Pol) (n : ℕ) :
    objectiveNStepValue D r γ π n = FinDist.expect (discountedReturn r γ) (D π n) := by
  unfold objectiveNStepValue; rfl

/-- Weak objective-goal policy preference induced by reward `r` and discount `γ`. -/
def ObjectivePolicyPrefReward {Obs Pol : Type*} (D : Pol → ℕ → FinDist (List Obs))
    (r γ : Obs → ℝ) (π₁ π₂ : Pol) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, objectiveNStepValue D r γ π₂ n ≤ objectiveNStepValue D r γ π₁ n

/-- Definitional unfolding of `ObjectivePolicyPrefReward`. -/
theorem objectivePolicyPrefReward_def {Obs Pol : Type*} (D : Pol → ℕ → FinDist (List Obs))
    (r γ : Obs → ℝ) (π₁ π₂ : Pol) :
    ObjectivePolicyPrefReward D r γ π₁ π₂ =
      (∃ N : ℕ, ∀ n ≥ N, objectiveNStepValue D r γ π₂ n ≤ objectiveNStepValue D r γ π₁ n) := by
  unfold ObjectivePolicyPrefReward; rfl

/-- Characterization of `ObjectivePolicyPrefReward`. -/
@[simp]
theorem objectivePolicyPrefReward_iff {Obs Pol : Type*} (D : Pol → ℕ → FinDist (List Obs))
    (r γ : Obs → ℝ) (π₁ π₂ : Pol) :
    ObjectivePolicyPrefReward D r γ π₁ π₂ ↔
      ∃ N : ℕ, ∀ n ≥ N, objectiveNStepValue D r γ π₂ n ≤ objectiveNStepValue D r γ π₁ n :=
  Iff.rfl

/-- Strict objective-goal policy preference induced by reward `r` and discount `γ`. -/
def ObjectivePolicyStrictPrefReward {Obs Pol : Type*} (D : Pol → ℕ → FinDist (List Obs))
    (r γ : Obs → ℝ) (π₁ π₂ : Pol) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, objectiveNStepValue D r γ π₂ n < objectiveNStepValue D r γ π₁ n

/-- Definitional unfolding of `ObjectivePolicyStrictPrefReward`. -/
theorem objectivePolicyStrictPrefReward_def {Obs Pol : Type*} (D : Pol → ℕ → FinDist (List Obs))
    (r γ : Obs → ℝ) (π₁ π₂ : Pol) :
    ObjectivePolicyStrictPrefReward D r γ π₁ π₂ =
      (∃ N : ℕ, ∀ n ≥ N, objectiveNStepValue D r γ π₂ n < objectiveNStepValue D r γ π₁ n) := by
  unfold ObjectivePolicyStrictPrefReward; rfl

/-- Characterization of `ObjectivePolicyStrictPrefReward`. -/
@[simp]
theorem objectivePolicyStrictPrefReward_iff {Obs Pol : Type*} (D : Pol → ℕ → FinDist (List Obs))
    (r γ : Obs → ℝ) (π₁ π₂ : Pol) :
    ObjectivePolicyStrictPrefReward D r γ π₁ π₂ ↔
      ∃ N : ℕ, ∀ n ≥ N, objectiveNStepValue D r γ π₂ n < objectiveNStepValue D r γ π₁ n :=
  Iff.rfl

end EnvironmentsPolicies

end Papers.arxiv_2212_10420

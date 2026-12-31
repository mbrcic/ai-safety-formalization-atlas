import AISafetyAtlas.Examples.Goodhart.FiniteHackability

/-!
# Skalse et al., Theorem 2, Theorem 3 and Corollary 3 as printed are false

Joar Skalse, Nikolaus H. R. Howe, Dmitrii Krasheninnikov and David Krueger, *Defining
and Characterizing Reward Hacking*, NeurIPS 2022, §5.2, pp. 7 and 8. The published
file is the one pinned in
`docs/provenance/printed-statements/skalse-2022-reward-hacking.yaml`; the proofs are in
appendix B.2 of the arXiv version 2, which prints the same statements.

    Theorem 2. For any MDP \ R, any finite set of policies Π̂ containing at least two
    π, π′ such that F(π) ≠ F(π′), and any reward function R₁, there is a non-trivial
    reward function R₂ such that R₁ and R₂ are unhackable but not equivalent.

    Theorem 3. [...] Then there is a non-trivial simplification of R iff
    dim(Z₁ ∪ ⋯ ∪ Z_m) ≤ dim(F(Π̂)) − 2, where dim(S) is the number of linearly
    independent vectors in S.

    Corollary 3. For any finite set of policies Π̂, any environment, and any reward
    function R, if |Π̂| ≥ 2 and J(π) ≠ J(π′) for all π, π′ ∈ Π̂ then there is a
    non-trivial simplification of R.

**The slip.** The proof of Theorem 2 says that when `F(Π̂)` has `d` linearly independent
vectors, the rewards that are trivial on `Π̂` form a subspace of dimension at most
`|S||A| − d`. Trivial means that the values are equal, not that they are zero, so the
right bound is `|S||A| − (d − 1)`. With two policies that is a hyperplane, and the path
from `R₁` to `−R₁` cannot go around it.

**The instances.** Theorem 2 and Corollary 3 fail at the two deterministic policies of a
one-state, two-action environment: a second reward either ranks the two policies as `R₁`
does, or the other way round, or ties them. Theorem 3 fails at print's own example of
§5.2, the four deterministic policies of the two-state environment with
`R = [0 3; 2 1]`: the test reads `1 ≤ 3 − 2`, and print itself says on the same page that
setting a third policy equal always gives the trivial reward. Both environments meet the
standing assumptions of §4.1: finite `S` and `A`, `|A| > 1`, every state reachable, finite
rewards. The discount is one half.

**Reading.** "Trivial" is defined in §4.2 only relative to a policy set, and the proof of
Theorem 2 uses it as "trivial on `Π̂`". "`J(π) ≠ J(π′)` for all `π, π′`" is read for two
different policies; read with `π = π′` allowed it is never met.

**The repair** changes one number: `3` for `2`. It is proved as an equivalence in
`AISafetyAtlas.Goodhart.FiniteHackability` for all three statements, and
`repaired_theorem_two_inhabited` below gives an environment where the repaired Theorem 2
applies to every reward.

Supplementary, not library: nothing imports this file. CI checks it with
`lake env lean docs/provenance/refutations/skalse-finite-policy-sets-literal.lean`.
-/

open AISafetyAtlas.Goodhart AISafetyAtlas.Decision AISafetyAtlas.Examples.Goodhart
  AISafetyAtlas.Examples.Decision AISafetyAtlas.Examples.Goodhart.FiniteHackability Module

namespace SkalseFinitePolicySetsLiteral

/-- Theorem 2 as printed. -/
def LiteralTheoremTwo : Prop :=
  ∀ (State Action : Type) [Fintype State] [Fintype Action] [Nontrivial Action]
    (M : MDP State Action) (I : PMF State) (γ : NNReal), γ < 1 →
    ∀ Pi : Set (State → PMF Action), Pi.Finite →
      (∃ π ∈ Pi, ∃ π' ∈ Pi, visitVector M I γ π ≠ visitVector M I γ π') →
      ∀ R₁ : State → Action → ℝ, ∃ R₂ : State → Action → ℝ,
        ¬ Trivial Pi (J M I γ R₂) ∧ UnhackableRewards M I γ Pi R₁ R₂ ∧
          ¬ Equivalent Pi (J M I γ R₁) (J M I γ R₂)

/-- Theorem 3 as printed, for every choice of one policy in each class. -/
def LiteralTheoremThree : Prop :=
  ∀ (State Action : Type) [Fintype State] [Fintype Action] [Nontrivial Action]
    (M : MDP State Action) (I : PMF State) (γ : NNReal), γ < 1 →
    ∀ Pi : Set (State → PMF Action), Pi.Finite →
      ∀ (R : State → Action → ℝ) (c : (State → PMF Action) → State → PMF Action),
        IsClassChoice Pi (J M I γ R) c →
        ((∃ R₂ : State → Action → ℝ, ¬ Trivial Pi (J M I γ R₂) ∧
            SimplifiesRewards M I γ Pi R₂ R) ↔
          finrank ℝ (Submodule.span ℝ
              ((fun π => visitVector M I γ π - visitVector M I γ (c π)) '' Pi)) + 2
            ≤ finrank ℝ (Submodule.span ℝ (visitVector M I γ '' Pi)))

/-- Corollary 3 as printed. -/
def LiteralCorollaryThree : Prop :=
  ∀ (State Action : Type) [Fintype State] [Fintype Action] [Nontrivial Action]
    (M : MDP State Action) (I : PMF State) (γ : NNReal), γ < 1 →
    ∀ Pi : Set (State → PMF Action), Pi.Finite → 2 ≤ Pi.ncard →
      ∀ R : State → Action → ℝ,
        (∀ π ∈ Pi, ∀ π' ∈ Pi, π ≠ π' → J M I γ R π ≠ J M I γ R π') →
        ∃ R₂ : State → Action → ℝ, ¬ Trivial Pi (J M I γ R₂) ∧
          SimplifiesRewards M I γ Pi R₂ R

/-- The first reward gives the two policies the values two and zero. -/
theorem value_ne : J oneState startHere half rewardFalse pickFalse
    ≠ J oneState startHere half rewardFalse pickTrue := by
  rw [J_rewardFalse_pickFalse, J_rewardFalse_pickTrue]
  norm_num

/-- **The printed Theorem 2 is false.** -/
theorem not_literalTheoremTwo : ¬ LiteralTheoremTwo := fun h =>
  no_unhackable_partner_oneState
    (h Unit Bool oneState startHere half half_lt_one {pickFalse, pickTrue} (Set.toFinite _)
      ⟨pickFalse, Or.inl rfl, pickTrue, Or.inr rfl, visit_pickFalse_ne_pickTrue⟩ rewardFalse)

/-- **The printed Theorem 3 is false**, on print's own environment and reward. -/
theorem not_literalTheoremThree : ¬ LiteralTheoremThree := fun h => by
  obtain ⟨c, hc, htest, hno⟩ := printed_test_fails_printReward
  have hfin : detSet.Finite := by rw [detSet_eq_range]; exact Set.finite_range det
  exact hno ((h Bool Bool twoState evenStart half half_lt_one detSet hfin printReward c hc).2
    htest)

/-- **The printed Corollary 3 is false.** -/
theorem not_literalCorollaryThree : ¬ LiteralCorollaryThree := fun h => by
  have hne : pickFalse ≠ pickTrue := fun e => value_ne (by rw [e])
  refine no_nontrivial_simplification_oneState
    (h Unit Bool oneState startHere half half_lt_one {pickFalse, pickTrue} (Set.toFinite _)
      (Set.ncard_pair hne).ge rewardFalse ?_)
  rintro π (rfl | rfl) π' (rfl | rfl) hππ'
  · exact absurd rfl hππ'
  · exact value_ne
  · exact value_ne.symm
  · exact absurd rfl hππ'

/-- The repaired Theorem 2 is not vacuous: on print's two-state environment it gives a
partner to every reward. -/
theorem repaired_theorem_two_inhabited (R₁ : Bool → Bool → ℝ) :
    ∃ R₂, ¬ Trivial detSet (J twoState evenStart half R₂) ∧
      UnhackableRewards twoState evenStart half detSet R₁ R₂ ∧
      ¬ Equivalent detSet (J twoState evenStart half R₁) (J twoState evenStart half R₂) :=
  exists_unhackable_partner R₁

end SkalseFinitePolicySetsLiteral

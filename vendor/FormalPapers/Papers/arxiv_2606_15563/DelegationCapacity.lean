module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos R. B. Azevedo, "Minimal Oversight:
   Uncertainty-Aware Governance for Delegated AI Systems", arXiv:2606.15563 (v1),
   https://arxiv.org/abs/2606.15563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Governed Delegation Channel, Single-Letter Capacity, and Quality Target

Formalizes the single-node information-theoretic channel model and coding theorem of
`arXiv:2606.15563v1` (Section 1, *Delegation capacity*):

- **Governed delegation channel (Definition 1)**: `governedActionPMF` models a stationary
  symbolwise Bernoulli($q$) review action $A \sim \mathrm{Bern}(q)$ ($q \le B$),
  `governedNodeActionChannels` pairs the unreviewed channel $\mathrm{BSC}(\varepsilon_0)$
  ($\varepsilon_0 = 1 - \sigma_{\mathrm{skill}}$) with the reviewed channel
  $\mathrm{BSC}(\varepsilon_1)$ ($\varepsilon_1 = (1 - \sigma_{\mathrm{skill}})(1 - c)$), and
  `governedNodeChannel` realizes the revealed-action channel $X \mapsto (Y, A)$ via
  `InformationTheory.stateAwareChannel`, contrasted with `unloggedNodeChannel`
  (`InformationTheory.marginalStateChannel`), which equals
  $\mathrm{BSC}((1 - q)\varepsilon_0 + q\varepsilon_1)$
  (`unloggedNodeChannel_eq_binarySymmetricChannel`).
- **Single-letter revealed-action capacity**: `infoCapacity_governedNodeChannel` proves that
  the Shannon capacity of `governedNodeChannel` equals
  $(1 - q)(1 - H_2(\varepsilon_0)) + q(1 - H_2(\varepsilon_1))$,
  `delegationRate_le_delegationCapacity` proves maximization at $q^* = B$ for
  $0 \le \varepsilon_1 \le \varepsilon_0 \le 1/2$, and `infoCapacity_unloggedNodeChannel_eq`
  evaluates the unlogged capacity $1 - H_2((1 - q)\varepsilon_0 + q\varepsilon_1)$.
- **Delegation Capacity Theorem (Theorem 1)**: `delegationCapacity_achievability_maxRate` and
  `delegationCapacity_achievability_avgRate` prove achievability for any rate
  $0 \le R < C_{\mathrm{del}}(B)$; `delegationCapacity_converse_avgRate`,
  `delegationCapacity_converse_maxRate`, `delegationCapacity_converse_not_tendsto_zero`, and
  `delegationCapacity_converse_liminf_pos` prove the converse ($0 < \liminf_{n \to \infty}
  P_e^{(n)}$) for $R > C_{\mathrm{del}}(B)$ and blocklength-indexed admissible policies
  $q(n) \in [0, B]$.
- **Operational quality target corollary**: `qualityTargetMutualInfo_lt_iff` establishes the
  equivalence $1 - H_2(1 - p_{\min}) < C_{\mathrm{del}}(B) \iff p_{\min} < p^*$ on $[1/2, 1]$.

(Serial channel composition, multi-stage cascades, the Theorem 1 cascade equality analysis, and
the DAG cut-set bound live in `Papers.arxiv_2606_15563.SerialChannels`, `DelegationCascade`,
`CascadeErratum`, and `DelegationCutSet`.)

## Main declarations

- `Papers.arxiv_2606_15563.governedActionPMF`,
  `Papers.arxiv_2606_15563.governedNodeActionChannels`,
  `Papers.arxiv_2606_15563.governedNodeChannel`,
  `Papers.arxiv_2606_15563.unloggedNodeChannel`,
  `Papers.arxiv_2606_15563.unreviewedCrossover`,
  `Papers.arxiv_2606_15563.reviewedCrossover`,
  `Papers.arxiv_2606_15563.unloggedNodeChannel_eq_binarySymmetricChannel`.
- `Papers.arxiv_2606_15563.delegationRate`,
  `Papers.arxiv_2606_15563.delegationCapacity`,
  `Papers.arxiv_2606_15563.infoCapacity_governedNodeChannel`,
  `Papers.arxiv_2606_15563.delegationRate_le_delegationCapacity`,
  `Papers.arxiv_2606_15563.infoCapacity_unloggedNodeChannel_le`,
  `Papers.arxiv_2606_15563.infoCapacity_unloggedNodeChannel_eq`.
- `Papers.arxiv_2606_15563.delegationCapacity_achievability_maxRate`,
  `Papers.arxiv_2606_15563.delegationCapacity_achievability_avgRate`,
  `Papers.arxiv_2606_15563.delegationCapacity_converse_avgRate`,
  `Papers.arxiv_2606_15563.delegationCapacity_converse_maxRate`,
  `Papers.arxiv_2606_15563.delegationCapacity_converse_not_tendsto_zero`,
  `Papers.arxiv_2606_15563.delegationCapacity_converse_liminf_pos`.
- `Papers.arxiv_2606_15563.qualityTargetMutualInfo`,
  `Papers.arxiv_2606_15563.qualityTargetMutualInfo_lt_iff`.

## Source correspondence

In `paper_complete.tex` (`arXiv:2606.15563v1`):
- Definition 1 (lines 703–731): `governedActionPMF`, `governedNodeActionChannels`,
  `governedNodeChannel`, `unreviewedCrossover`, `reviewedCrossover`.
- Eq. (13) (lines 755–784): `delegationRate`, `delegationCapacity`,
  `infoCapacity_governedNodeChannel`, `delegationRate_le_delegationCapacity`,
  `unloggedNodeChannel`, `unloggedNodeChannel_eq_binarySymmetricChannel`,
  `infoCapacity_unloggedNodeChannel_le`, `infoCapacity_unloggedNodeChannel_eq`.
- Theorem 1 (lines 789–841): `delegationCapacity_achievability_maxRate`,
  `delegationCapacity_achievability_avgRate`, `delegationCapacity_converse_avgRate`,
  `delegationCapacity_converse_maxRate`, `delegationCapacity_converse_not_tendsto_zero`,
  `delegationCapacity_converse_liminf_pos`.
- Corollary (quality target) (lines 864–876): `qualityTargetMutualInfo`,
  `qualityTargetMutualInfo_lt_iff`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open Filter Set Topology

namespace Papers.arxiv_2606_15563

/-! ### Definition 1: Governed delegation channel -/

/-- Unreviewed BSC crossover probability $\varepsilon_0 = 1 - \sigma_{\mathrm{skill}}$. -/
def unreviewedCrossover (σ_skill : ℝ) : ℝ :=
  1 - σ_skill

/-- Definitional unfolding of `unreviewedCrossover`. -/
lemma unreviewedCrossover_def (σ_skill : ℝ) :
    unreviewedCrossover σ_skill = 1 - σ_skill := by rfl

/-- Reviewed BSC crossover probability $\varepsilon_1 = (1 - \sigma_{\mathrm{skill}})(1 - c)$. -/
def reviewedCrossover (σ_skill c : ℝ) : ℝ :=
  (1 - σ_skill) * (1 - c)

/-- Definitional unfolding of `reviewedCrossover`. -/
lemma reviewedCrossover_def (σ_skill c : ℝ) :
    reviewedCrossover σ_skill c = (1 - σ_skill) * (1 - c) := by rfl

/-- When $\sigma_{\mathrm{skill}} \in (0, 1)$ and $c \in (0, 1]$, the delegation crossover
probabilities satisfy $0 \le \varepsilon_1 < \varepsilon_0 < 1$. -/
theorem reviewedCrossover_lt_unreviewedCrossover {σ_skill c : ℝ}
    (hskill0 : 0 < σ_skill) (hskill1 : σ_skill < 1) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    0 ≤ reviewedCrossover σ_skill c ∧
      reviewedCrossover σ_skill c < unreviewedCrossover σ_skill ∧
      unreviewedCrossover σ_skill < 1 := by
  rw [reviewedCrossover_def, unreviewedCrossover_def]
  refine ⟨mul_nonneg (sub_nonneg.mpr hskill1.le) (sub_nonneg.mpr hc1), ?_, by linarith⟩
  nlinarith

/-- Bernoulli($q$) review action probability mass function on `Bool`, assigning probability $q$
to review (`true`) and $1 - q$ to no review (`false`). -/
def governedActionPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun a : Bool ↦ ENNReal.ofReal (if a then q else 1 - q))
    (by simp [← ENNReal.ofReal_add, hq0, sub_nonneg.mpr hq1])

/-- Definitional unfolding of `governedActionPMF`. -/
lemma governedActionPMF_def (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    governedActionPMF q hq0 hq1 =
      PMF.ofFintype (fun a : Bool ↦ ENNReal.ofReal (if a then q else 1 - q))
        (by simp [← ENNReal.ofReal_add, hq0, sub_nonneg.mpr hq1]) := by rfl

/-- Pointwise evaluation of `governedActionPMF`. -/
@[simp, grind =]
theorem governedActionPMF_apply (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a : Bool) :
    governedActionPMF q hq0 hq1 a = ENNReal.ofReal (if a then q else 1 - q) := by rfl

/-- Action-dependent channel family $a \mapsto P_{Y \mid X, A = a}$, mapping `false` to
$\mathrm{BSC}(\varepsilon_0)$ and `true` to $\mathrm{BSC}(\varepsilon_1)$. -/
def governedNodeActionChannels (ε₀ ε₁ : ℝ) (h0 : 0 ≤ ε₀) (h0' : ε₀ ≤ 1)
    (h1 : 0 ≤ ε₁) (h1' : ε₁ ≤ 1) : Bool → InformationTheory.DiscreteChannel Bool Bool :=
  fun a ↦ if a then InformationTheory.binarySymmetricChannel ε₁ h1 h1'
    else InformationTheory.binarySymmetricChannel ε₀ h0 h0'

/-- Definitional unfolding of `governedNodeActionChannels`. -/
lemma governedNodeActionChannels_def (ε₀ ε₁ : ℝ) (h0 : 0 ≤ ε₀) (h0' : ε₀ ≤ 1)
    (h1 : 0 ≤ ε₁) (h1' : ε₁ ≤ 1) :
    governedNodeActionChannels ε₀ ε₁ h0 h0' h1 h1' =
      fun a ↦ if a then InformationTheory.binarySymmetricChannel ε₁ h1 h1'
        else InformationTheory.binarySymmetricChannel ε₀ h0 h0' := by rfl

/-- Revealed-action governed delegation channel $X \mapsto (Y, A)$ under stationary symbolwise
review $A \sim \mathrm{Bern}(q)$ independent of $X$, where the governance log $A$ is observed
by the decoder/evaluator. -/
def governedNodeChannel (ε₀ ε₁ q : ℝ) (h0 : 0 ≤ ε₀) (h0' : ε₀ ≤ 1)
    (h1 : 0 ≤ ε₁) (h1' : ε₁ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    InformationTheory.DiscreteChannel Bool (Bool × Bool) :=
  InformationTheory.stateAwareChannel (governedActionPMF q hq0 hq1)
    (governedNodeActionChannels ε₀ ε₁ h0 h0' h1 h1')

/-- Definitional unfolding of `governedNodeChannel`. -/
lemma governedNodeChannel_def (ε₀ ε₁ q : ℝ) (h0 : 0 ≤ ε₀) (h0' : ε₀ ≤ 1)
    (h1 : 0 ≤ ε₁) (h1' : ε₁ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    governedNodeChannel ε₀ ε₁ q h0 h0' h1 h1' hq0 hq1 =
      InformationTheory.stateAwareChannel (governedActionPMF q hq0 hq1)
        (governedNodeActionChannels ε₀ ε₁ h0 h0' h1 h1') := by rfl

/-- Unlogged (action-marginalized) delegation channel $X \mapsto Y$ when the review action log
$A$ is hidden from the decoder/evaluator. -/
def unloggedNodeChannel (ε₀ ε₁ q : ℝ) (h0 : 0 ≤ ε₀) (h0' : ε₀ ≤ 1)
    (h1 : 0 ≤ ε₁) (h1' : ε₁ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    InformationTheory.DiscreteChannel Bool Bool :=
  InformationTheory.marginalStateChannel (governedActionPMF q hq0 hq1)
    (governedNodeActionChannels ε₀ ε₁ h0 h0' h1 h1')

/-- Definitional unfolding of `unloggedNodeChannel`. -/
lemma unloggedNodeChannel_def (ε₀ ε₁ q : ℝ) (h0 : 0 ≤ ε₀) (h0' : ε₀ ≤ 1)
    (h1 : 0 ≤ ε₁) (h1' : ε₁ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    unloggedNodeChannel ε₀ ε₁ q h0 h0' h1 h1' hq0 hq1 =
      InformationTheory.marginalStateChannel (governedActionPMF q hq0 hq1)
        (governedNodeActionChannels ε₀ ε₁ h0 h0' h1 h1') := by rfl

/-! ### Single-letter revealed-action capacity -/

/-- Single-letter revealed-action rate $(1 - q)(1 - H_2(\varepsilon_0)) +
q(1 - H_2(\varepsilon_1))$ at review fraction $q$. -/
def delegationRate (ε₀ ε₁ q : ℝ) : ℝ :=
  (1 - q) * (1 - Real.qaryEntropyBase 2 ε₀) + q * (1 - Real.qaryEntropyBase 2 ε₁)

/-- Definitional unfolding of `delegationRate`. -/
lemma delegationRate_def (ε₀ ε₁ q : ℝ) :
    delegationRate ε₀ ε₁ q =
      (1 - q) * (1 - Real.qaryEntropyBase 2 ε₀) + q * (1 - Real.qaryEntropyBase 2 ε₁) := by rfl

/-- Revealed-action delegation channel capacity $C_{\mathrm{del}}(B) =
(1 - B)(1 - H_2(\varepsilon_0)) + B(1 - H_2(\varepsilon_1))$ at budget $B$. -/
def delegationCapacity (ε₀ ε₁ B : ℝ) : ℝ :=
  delegationRate ε₀ ε₁ B

/-- Definitional unfolding of `delegationCapacity`. -/
lemma delegationCapacity_def (ε₀ ε₁ B : ℝ) :
    delegationCapacity ε₀ ε₁ B = delegationRate ε₀ ε₁ B := by rfl

/-- **Exact Shannon capacity of the revealed-action node channel**:
$C(P_{Y, A \mid X}^{(q)}) = (1 - q)(1 - H_2(\varepsilon_0)) + q(1 - H_2(\varepsilon_1))$. -/
theorem infoCapacity_governedNodeChannel (ε₀ ε₁ q : ℝ) (h0 : 0 ≤ ε₀) (h0' : ε₀ ≤ 1)
    (h1 : 0 ≤ ε₁) (h1' : ε₁ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    InformationTheory.infoCapacity
        (governedNodeChannel ε₀ ε₁ q h0 h0' h1 h1' hq0 hq1) =
      delegationRate ε₀ ε₁ q := by
  have hsum_eval :
      ∑ a : Bool, (governedActionPMF q hq0 hq1 a).toReal *
        (1 - Real.qaryEntropyBase 2 (if a then ε₁ else ε₀)) =
      delegationRate ε₀ ε₁ q := by
    rw [Fintype.sum_bool, governedActionPMF_apply, governedActionPMF_apply]
    simp only [↓reduceIte, Bool.false_eq_true, ENNReal.toReal_ofReal hq0,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hq1), delegationRate_def, add_comm]
  refine le_antisymm ?_ ?_
  · rw [governedNodeChannel_def]
    refine (InformationTheory.infoCapacity_stateAwareChannel_le _ _).trans_eq ?_
    rw [← hsum_eval]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    cases a <;> simp [governedNodeActionChannels_def,
      InformationTheory.infoCapacity_binarySymmetricChannel]
  · rw [← hsum_eval]
    have hle := InformationTheory.channelMutualInfo_le_infoCapacity
      (PMF.uniformFintype Bool) (governedNodeChannel ε₀ ε₁ q h0 h0' h1 h1' hq0 hq1)
    refine le_trans ?_ hle
    rw [governedNodeChannel_def, InformationTheory.channelMutualInfo_stateAwareChannel]
    refine Finset.sum_le_sum fun a _ ↦ le_of_eq ?_
    cases a <;> simp [governedNodeActionChannels_def,
      InformationTheory.channelMutualInfo_uniformFintype_binarySymmetricChannel]

/-- For $0 \le \varepsilon_1 \le \varepsilon_0 \le 1/2$ and any admissible review fraction
$q \le B$, the revealed-action rate is maximized at $q^* = B$:
`delegationRate ε₀ ε₁ q ≤ delegationCapacity ε₀ ε₁ B`. -/
theorem delegationRate_le_delegationCapacity {ε₀ ε₁ q B : ℝ}
    (h1 : 0 ≤ ε₁) (h10 : ε₁ ≤ ε₀) (h0 : ε₀ ≤ 1 / 2) (hqB : q ≤ B) :
    delegationRate ε₀ ε₁ q ≤ delegationCapacity ε₀ ε₁ B := by
  have hent_le : Real.qaryEntropyBase 2 ε₁ ≤ Real.qaryEntropyBase 2 ε₀ :=
    (Real.qaryEntropyBase_strictMonoOn (by norm_num)).monotoneOn
      ⟨h1, by linarith⟩ ⟨h1.trans h10, by linarith⟩ h10
  rw [delegationCapacity_def, delegationRate_def, delegationRate_def]
  nlinarith

/-- With hidden governance logs, the unlogged delegation channel reduces to the averaged
binary symmetric channel $\mathrm{BSC}((1 - q)\varepsilon_0 + q\varepsilon_1)$. -/
theorem unloggedNodeChannel_eq_binarySymmetricChannel (ε₀ ε₁ q : ℝ)
    (h0 : 0 ≤ ε₀) (h0' : ε₀ ≤ 1) (h1 : 0 ≤ ε₁) (h1' : ε₁ ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    unloggedNodeChannel ε₀ ε₁ q h0 h0' h1 h1' hq0 hq1 =
      InformationTheory.binarySymmetricChannel ((1 - q) * ε₀ + q * ε₁)
        (by nlinarith) (by nlinarith) := by
  ext x y
  apply (ENNReal.toReal_eq_toReal_iff' ((unloggedNodeChannel _ _ _ _ _ _ _ _ _ x).apply_ne_top y)
    ((InformationTheory.binarySymmetricChannel _ _ _ x).apply_ne_top y)).mp
  rw [unloggedNodeChannel_def, InformationTheory.marginalStateChannel_apply_fintype,
    Fintype.sum_bool, ENNReal.toReal_add
      (ENNReal.mul_ne_top ((governedActionPMF q hq0 hq1).apply_ne_top true)
        ((governedNodeActionChannels ε₀ ε₁ h0 h0' h1 h1' true x).apply_ne_top y))
      (ENNReal.mul_ne_top ((governedActionPMF q hq0 hq1).apply_ne_top false)
        ((governedNodeActionChannels ε₀ ε₁ h0 h0' h1 h1' false x).apply_ne_top y)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, governedActionPMF_apply, governedActionPMF_apply]
  simp only [↓reduceIte, Bool.false_eq_true, ENNReal.toReal_ofReal hq0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq1), governedNodeActionChannels_def,
    InformationTheory.toReal_binarySymmetricChannel_apply]
  cases x <;> cases y <;> simp <;> ring

/-- Exact Shannon capacity of the unlogged delegation channel:
$C_{\mathrm{unlogged}}(q) = 1 - H_2((1 - q)\varepsilon_0 + q\varepsilon_1)$. -/
theorem infoCapacity_unloggedNodeChannel_eq (ε₀ ε₁ q : ℝ)
    (h0 : 0 ≤ ε₀) (h0' : ε₀ ≤ 1) (h1 : 0 ≤ ε₁) (h1' : ε₁ ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    InformationTheory.infoCapacity (unloggedNodeChannel ε₀ ε₁ q h0 h0' h1 h1' hq0 hq1) =
      1 - Real.qaryEntropyBase 2 ((1 - q) * ε₀ + q * ε₁) := by
  rw [unloggedNodeChannel_eq_binarySymmetricChannel,
    InformationTheory.infoCapacity_binarySymmetricChannel]

/-- Unlogged review (hiding the governance action log $A$) has capacity bounded above by the
revealed-action capacity. -/
theorem infoCapacity_unloggedNodeChannel_le (ε₀ ε₁ q : ℝ) (h0 : 0 ≤ ε₀) (h0' : ε₀ ≤ 1)
    (h1 : 0 ≤ ε₁) (h1' : ε₁ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    InformationTheory.infoCapacity (unloggedNodeChannel ε₀ ε₁ q h0 h0' h1 h1' hq0 hq1) ≤
      delegationRate ε₀ ε₁ q := by
  rw [unloggedNodeChannel_def, ← infoCapacity_governedNodeChannel ε₀ ε₁ q h0 h0' h1 h1' hq0 hq1,
    governedNodeChannel_def]
  exact InformationTheory.infoCapacity_marginalStateChannel_le _ _

/-! ### Theorem 1: Delegation Capacity (Achievability and Converse) -/

/-- **Theorem 1 (Achievability, maximal block error)**: under stationary symbolwise review at
budget $q = B$ with recorded governance actions, every rate $0 \le R < C_{\mathrm{del}}(B)$ is
achievable with vanishing maximal block error probability. -/
theorem delegationCapacity_achievability_maxRate {ε₀ ε₁ B R : ℝ}
    (h0 : 0 ≤ ε₀) (h0' : ε₀ ≤ 1) (h1 : 0 ≤ ε₁) (h1' : ε₁ ≤ 1)
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hR0 : 0 ≤ R) (hR : R < delegationCapacity ε₀ ε₁ B) :
    InformationTheory.IsAchievableMaxRate
      (governedNodeChannel ε₀ ε₁ B h0 h0' h1 h1' hB0 hB1) R := by
  rw [delegationCapacity_def,
    ← infoCapacity_governedNodeChannel ε₀ ε₁ B h0 h0' h1 h1' hB0 hB1] at hR
  exact InformationTheory.isAchievableMaxRate_of_lt_infoCapacity hR0 hR

/-- **Theorem 1 (Achievability, average block error)**: every rate
$0 \le R < C_{\mathrm{del}}(B)$ is achievable with vanishing average block error probability. -/
theorem delegationCapacity_achievability_avgRate {ε₀ ε₁ B R : ℝ}
    (h0 : 0 ≤ ε₀) (h0' : ε₀ ≤ 1) (h1 : 0 ≤ ε₁) (h1' : ε₁ ≤ 1)
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hR0 : 0 ≤ R) (hR : R < delegationCapacity ε₀ ε₁ B) :
    InformationTheory.IsAchievableAvgRate
      (governedNodeChannel ε₀ ε₁ B h0 h0' h1 h1' hB0 hB1) R := by
  rw [delegationCapacity_def,
    ← infoCapacity_governedNodeChannel ε₀ ε₁ B h0 h0' h1 h1' hB0 hB1] at hR
  exact InformationTheory.isAchievableAvgRate_of_lt_infoCapacity hR0 hR

/-- **Theorem 1 (Converse, average block error)**: for $0 \le \varepsilon_1 \le \varepsilon_0
\le 1/2$ and any stationary symbolwise policy $q \in [0, B]$, no rate $R > C_{\mathrm{del}}(B)$
is achievable. -/
theorem delegationCapacity_converse_avgRate {ε₀ ε₁ q B R : ℝ}
    (h1 : 0 ≤ ε₁) (h10 : ε₁ ≤ ε₀) (h0 : ε₀ ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hqB : q ≤ B) (hB1 : B ≤ 1)
    (hR : delegationCapacity ε₀ ε₁ B < R) :
    ¬ InformationTheory.IsAchievableAvgRate
      (governedNodeChannel ε₀ ε₁ q (h1.trans h10) (h0.trans (by norm_num))
        h1 (h10.trans (h0.trans (by norm_num))) hq0 (hqB.trans hB1)) R := by
  intro hach
  have hle := hach.le_infoCapacity
  rw [infoCapacity_governedNodeChannel] at hle
  linarith [delegationRate_le_delegationCapacity h1 h10 h0 hqB]

/-- **Theorem 1 (Converse, maximal block error)**: no rate $R > C_{\mathrm{del}}(B)$ is
achievable under maximal block error. -/
theorem delegationCapacity_converse_maxRate {ε₀ ε₁ q B R : ℝ}
    (h1 : 0 ≤ ε₁) (h10 : ε₁ ≤ ε₀) (h0 : ε₀ ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hqB : q ≤ B) (hB1 : B ≤ 1)
    (hR : delegationCapacity ε₀ ε₁ B < R) :
    ¬ InformationTheory.IsAchievableMaxRate
      (governedNodeChannel ε₀ ε₁ q (h1.trans h10) (h0.trans (by norm_num))
        h1 (h10.trans (h0.trans (by norm_num))) hq0 (hqB.trans hB1)) R := by
  intro hach
  have hle := hach.le_infoCapacity
  rw [infoCapacity_governedNodeChannel] at hle
  linarith [delegationRate_le_delegationCapacity h1 h10 h0 hqB]

/-- **Theorem 1 (Converse, non-vanishing block error)**: for any sequence of block codes of
asymptotic rate $\ge R > C_{\mathrm{del}}(B)$, the average block error probability cannot
converge to $0$. -/
theorem delegationCapacity_converse_not_tendsto_zero {ε₀ ε₁ q B R : ℝ}
    (h1 : 0 ≤ ε₁) (h10 : ε₁ ≤ ε₀) (h0 : ε₀ ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hqB : q ≤ B) (hB1 : B ≤ 1)
    (hR : delegationCapacity ε₀ ε₁ B < R)
    {M : ℕ → ℕ} (C : ∀ n, InformationTheory.ChannelBlockCode Bool (Bool × Bool) n (M n))
    (hMR : ∀ᶠ n in atTop, 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) :
    ¬ Tendsto (fun n ↦ InformationTheory.avgBlockError
      (governedNodeChannel ε₀ ε₁ q (h1.trans h10) (h0.trans (by norm_num))
        h1 (h10.trans (h0.trans (by norm_num))) hq0 (hqB.trans hB1)) (C n)) atTop (𝓝 0) := by
  intro herr
  have hle := InformationTheory.le_infoCapacity_of_tendsto_avgBlockError _ hMR herr
  rw [infoCapacity_governedNodeChannel] at hle
  linarith [delegationRate_le_delegationCapacity h1 h10 h0 hqB]

/-- **Theorem 1 (Converse, positive `liminf` block error)**: for $0 \le \varepsilon_1 \le
\varepsilon_0 \le 1/2$, any blocklength-indexed stationary symbolwise policy $q(n) \in [0, B]$
($B \le 1$), and block codes of asymptotic rate $\ge R > C_{\mathrm{del}}(B)$, the average
block error probability satisfies $0 < \liminf_{n \to \infty} P_e^{(n)}$. -/
theorem delegationCapacity_converse_liminf_pos {ε₀ ε₁ B R : ℝ}
    (h1 : 0 ≤ ε₁) (h10 : ε₁ ≤ ε₀) (h0 : ε₀ ≤ 1 / 2)
    (hB1 : B ≤ 1) (hR : delegationCapacity ε₀ ε₁ B < R)
    (q : ℕ → ℝ) (hq0 : ∀ n, 0 ≤ q n) (hqB : ∀ n, q n ≤ B)
    {M : ℕ → ℕ} (C : ∀ n, InformationTheory.ChannelBlockCode Bool (Bool × Bool) n (M n))
    (hMR : ∀ᶠ n in atTop, 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) :
    0 < Filter.liminf (fun n ↦ InformationTheory.avgBlockError
      (governedNodeChannel ε₀ ε₁ (q n) (h1.trans h10) (h0.trans (by norm_num))
        h1 (h10.trans (h0.trans (by norm_num))) (hq0 n) ((hqB n).trans hB1)) (C n)) atTop := by
  have hB0 : 0 ≤ B := (hq0 0).trans (hqB 0)
  have hC_nn : 0 ≤ delegationCapacity ε₀ ε₁ B := by
    rw [delegationCapacity_def,
      ← infoCapacity_governedNodeChannel ε₀ ε₁ B (h1.trans h10) (h0.trans (by norm_num))
        h1 (h10.trans (h0.trans (by norm_num))) hB0 hB1]
    exact InformationTheory.infoCapacity_nonneg _
  have hR_pos : 0 < R := hC_nn.trans_lt hR
  set δ : ℝ := R - delegationCapacity ε₀ ε₁ B
  have hδ_pos : 0 < δ := sub_pos.mpr hR
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hev : ∀ᶠ n in atTop, δ / (2 * R) ≤ InformationTheory.avgBlockError
      (governedNodeChannel ε₀ ε₁ (q n) (h1.trans h10) (h0.trans (by norm_num))
        h1 (h10.trans (h0.trans (by norm_num))) (hq0 n) ((hqB n).trans hB1)) (C n) := by
    filter_upwards [hMR, eventually_ge_atTop (max N 1)] with n ⟨hMn, hRn⟩ hn_ge
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn_ge
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hN_lt : (2 / δ : ℝ) < n := hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn_ge))
    have h2_lt : (2 : ℝ) < n * δ := (div_lt_iff₀ hδ_pos).mp hN_lt
    set Wn := governedNodeChannel ε₀ ε₁ (q n) (h1.trans h10) (h0.trans (by norm_num))
      h1 (h10.trans (h0.trans (by norm_num))) (hq0 n) ((hqB n).trans hB1)
    have hpe_le : InformationTheory.avgBlockError Wn (C n) ≤ 1 :=
      (InformationTheory.avgBlockError_le_maxBlockError Wn (C n) hMn).trans
        (InformationTheory.maxBlockError_le_one Wn (C n) hMn)
    have h1pe_nn : 0 ≤ 1 - InformationTheory.avgBlockError Wn (C n) := sub_nonneg.mpr hpe_le
    have hlog_ge : (n : ℝ) * R ≤ Real.logb 2 (M n) := by
      rw [mul_comm]
      exact (le_div_iff₀ hn_pos).mp hRn
    have hfano := InformationTheory.one_sub_avgBlockError_mul_logb_le hMn Wn (C n)
    have hcap_le : InformationTheory.infoCapacity Wn ≤ delegationCapacity ε₀ ε₁ B := by
      dsimp [Wn]
      rw [infoCapacity_governedNodeChannel]
      exact delegationRate_le_delegationCapacity h1 h10 h0 (hqB n)
    have hprod1 : (1 - InformationTheory.avgBlockError Wn (C n)) * ((n : ℝ) * R) ≤
        (1 - InformationTheory.avgBlockError Wn (C n)) * Real.logb 2 (M n) :=
      mul_le_mul_of_nonneg_left hlog_ge h1pe_nn
    have hprod2 : (n : ℝ) * InformationTheory.infoCapacity Wn + 1 ≤
        (n : ℝ) * delegationCapacity ε₀ ε₁ B + 1 := by
      nlinarith [hn_pos]
    have hmain : (1 - InformationTheory.avgBlockError Wn (C n)) * ((n : ℝ) * R) ≤
        (n : ℝ) * delegationCapacity ε₀ ε₁ B + 1 := hprod1.trans (hfano.trans hprod2)
    have hnR_pos : 0 < (n : ℝ) * R := mul_pos hn_pos hR_pos
    have hnum : (n : ℝ) * δ / 2 ≤ InformationTheory.avgBlockError Wn (C n) * ((n : ℝ) * R) := by
      have hδ_eq : (n : ℝ) * δ = (n : ℝ) * R - (n : ℝ) * delegationCapacity ε₀ ε₁ B := by
        dsimp [δ]; ring
      nlinarith
    have hdiv : (n : ℝ) * δ / 2 / ((n : ℝ) * R) ≤ InformationTheory.avgBlockError Wn (C n) :=
      (div_le_iff₀ hnR_pos).mpr hnum
    have hsimp : (n : ℝ) * δ / 2 / ((n : ℝ) * R) = δ / (2 * R) := by
      field_simp [hn_pos.ne', hR_pos.ne']
    rwa [← hsimp]
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ InformationTheory.avgBlockError
      (governedNodeChannel ε₀ ε₁ (q n) (h1.trans h10) (h0.trans (by norm_num))
        h1 (h10.trans (h0.trans (by norm_num))) (hq0 n) ((hqB n).trans hB1)) (C n)) := by
    refine ⟨1, fun a ha ↦ ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨n, hn⟩ := ha.exists
    have hle1 : InformationTheory.avgBlockError
        (governedNodeChannel ε₀ ε₁ (q n) (h1.trans h10) (h0.trans (by norm_num))
          h1 (h10.trans (h0.trans (by norm_num))) (hq0 n) ((hqB n).trans hB1)) (C n) ≤ 1 := by
      by_cases hM : 0 < M n
      · exact (InformationTheory.avgBlockError_le_maxBlockError _ (C n) hM).trans
          (InformationTheory.maxBlockError_le_one _ (C n) hM)
      · have hM0 : M n = 0 := Nat.eq_zero_of_not_pos hM
        simp [InformationTheory.avgBlockError_def, hM0]
    linarith [hn, hle1]
  exact lt_of_lt_of_le (div_pos hδ_pos (mul_pos (by norm_num) hR_pos))
    (Filter.le_liminf_of_le hcob hev)

/-! ### Operational quality target corollary -/

/-- Mutual information $1 - H_2(1 - p_{\min})$ associated with operational quality target
$p_{\min} \in [1/2, 1]$. -/
def qualityTargetMutualInfo (p_min : ℝ) : ℝ :=
  1 - Real.qaryEntropyBase 2 (1 - p_min)

/-- Definitional unfolding of `qualityTargetMutualInfo`. -/
lemma qualityTargetMutualInfo_def (p_min : ℝ) :
    qualityTargetMutualInfo p_min = 1 - Real.qaryEntropyBase 2 (1 - p_min) := by rfl

/-- **Corollary (quality target)**: for $p_{\min}, p^* \in [1/2, 1]$ where $p^*$ solves
$1 - H_2(1 - p^*) = C_{\mathrm{del}}(B)$, the quality target $p_{\min}$ satisfies
$1 - H_2(1 - p_{\min}) < C_{\mathrm{del}}(B)$ if and only if $p_{\min} < p^*$. -/
theorem qualityTargetMutualInfo_lt_iff {p_min p_star C_del : ℝ}
    (hp_min0 : 1 / 2 ≤ p_min) (hp_min1 : p_min ≤ 1)
    (hp_star0 : 1 / 2 ≤ p_star) (hp_star1 : p_star ≤ 1)
    (hstar : qualityTargetMutualInfo p_star = C_del) :
    qualityTargetMutualInfo p_min < C_del ↔ p_min < p_star := by
  rw [← hstar, qualityTargetMutualInfo_def, qualityTargetMutualInfo_def]
  have hmono := Real.qaryEntropyBase_strictMonoOn (by norm_num : 2 ≤ 2)
  have hm1 : 1 - p_min ∈ Icc (0 : ℝ) (1 - 1 / (2 : ℕ)) := ⟨by linarith, by norm_num; linarith⟩
  have hm2 : 1 - p_star ∈ Icc (0 : ℝ) (1 - 1 / (2 : ℕ)) := ⟨by linarith, by norm_num; linarith⟩
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have hle : 1 - p_min ≤ 1 - p_star := by linarith
    have hent := hmono.monotoneOn hm1 hm2 hle
    linarith
  · intro hlt
    have hlt' : 1 - p_star < 1 - p_min := by linarith
    have hent := hmono hm2 hm1 hlt'
    linarith

end Papers.arxiv_2606_15563

end

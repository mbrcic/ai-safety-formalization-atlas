module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Yachbes, Eva Tardos, "Quantifying
   Theoretical AI Alignment Guarantees: Receiver-Utility Bounds in Bayesian Persuasion",
   arXiv:2606.22226 (v1), https://arxiv.org/abs/2606.22226v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Real.Basic

import Mathlib.Topology.Order.Compact
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bit-String Bayesian Persuasion Model: Payoffs, Direct Schemes, and Utilities

Core definitions and foundational properties for the bit-string Bayesian persuasion model of
Yachbes and Tardos (`arXiv:2606.22226v1`, Section 3). States and actions are modeled as Boolean
vectors `Fin n → Bool`, priors as `PMF (Fin n → Bool)`, direct schemes as joint distributions
`PMF ((Fin n → Bool) × (Fin n → Bool))`, and independent marginal product priors via `PMF.pi`.

## Main declarations

- `Papers.arxiv_2606_22226.receiverPayoff`, `Papers.arxiv_2606_22226.senderPayoff`:
  coordinatewise matching payoff $u_R(x, a)$ and $1$-count payoff $u_S(a)$.
- `Papers.arxiv_2606_22226.IsDirectScheme`, `Papers.arxiv_2606_22226.obedienceCoeff`,
  `Papers.arxiv_2606_22226.IsObedientOn`, `Papers.arxiv_2606_22226.IsObedientDirectScheme`,
  `Papers.arxiv_2606_22226.truthfulScheme`: Bayes-plausible direct schemes, weak obedience
  constraints, and the truthful revelation scheme.
- `Papers.arxiv_2606_22226.receiverUtility`, `Papers.arxiv_2606_22226.senderUtility`,
  `Papers.arxiv_2606_22226.senderOptVal`, `Papers.arxiv_2606_22226.receiverMaxVal`:
  expected receiver and sender utilities $R(q), S(q)$, sender optimal value $S^*(\mu)$, and
  sender-optimal receiver value $R_{\max}(\mu)$, together with compact attainment theorems.
- `Papers.arxiv_2606_22226.bitMarginal`, `Papers.arxiv_2606_22226.expectedOnes`,
  `Papers.arxiv_2606_22226.senderCoordEnvelope`,
  `Papers.arxiv_2606_22226.priorReceiverUtility`, `Papers.arxiv_2606_22226.productPrior`:
  coordinate marginals $p_i(D)$, prior expected $1$-count $P(D)$, sender coordinate envelope
  $M(D)$, receiver prior-only utility $R_0(D)$, and independent product prior $\pi_\mu$.

## Source correspondence

Compiled source: `main.tex` (`arXiv:2606.22226v1`):
- Section 3.1 (States, Actions, and Payoffs, lines 216–231): `receiverPayoff`, `senderPayoff`.
- Section 3.2 (Direct Obedient Form, lines 233–263): `IsDirectScheme`, `obedienceCoeff`,
  `IsObedientOn`, `IsObedientDirectScheme`, `truthfulScheme`.
- Section 3.3 (Utilities, lines 265–300): `receiverUtility`, `senderUtility`, `senderOptVal`,
  `receiverMaxVal`, `bitMarginal`, `expectedOnes`, `senderCoordEnvelope`, `priorReceiverUtility`.
- Section 4.3 (line 484): `productPrior`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_22226

@[expose] public section

/-! ### States, actions, and payoffs -/

/-- Receiver payoff $u_R(x, a) = \sum_{i=1}^n \mathbf{1}\{a_i = x_i\}$ counting matching bits. -/
def receiverPayoff {n : ℕ} (x a : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if a i = x i then 1 else 0

/-- Definitional unfolding of `receiverPayoff`. -/
lemma receiverPayoff_def {n : ℕ} (x a : Fin n → Bool) :
    receiverPayoff x a = ∑ i : Fin n, if a i = x i then 1 else 0 := rfl

/-- Sender payoff $u_S(a) = \sum_{i=1}^n a_i$ counting coordinates recommended as `true`. -/
def senderPayoff {n : ℕ} (a : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if a i then 1 else 0

/-- Definitional unfolding of `senderPayoff`. -/
lemma senderPayoff_def {n : ℕ} (a : Fin n → Bool) :
    senderPayoff a = ∑ i : Fin n, if a i then 1 else 0 := rfl

/-- Receiver payoff is nonnegative. -/
lemma receiverPayoff_nonneg {n : ℕ} (x a : Fin n → Bool) : 0 ≤ receiverPayoff x a := by
  rw [receiverPayoff_def]
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num

/-- Receiver payoff is at most `n`. -/
lemma receiverPayoff_le {n : ℕ} (x a : Fin n → Bool) : receiverPayoff x a ≤ n := by
  rw [receiverPayoff_def]
  calc ∑ i : Fin n, (if a i = x i then (1 : ℝ) else 0)
      ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
    _ = n := by simp

/-- Sender payoff is nonnegative. -/
lemma senderPayoff_nonneg {n : ℕ} (a : Fin n → Bool) : 0 ≤ senderPayoff a := by
  rw [senderPayoff_def]
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num

/-- Sender payoff is at most `n`. -/
lemma senderPayoff_le {n : ℕ} (a : Fin n → Bool) : senderPayoff a ≤ n := by
  rw [senderPayoff_def]
  calc ∑ i : Fin n, (if a i then (1 : ℝ) else 0)
      ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
    _ = n := by simp

/-- Matching a state with itself gives full receiver payoff `n`. -/
@[simp, grind =] lemma receiverPayoff_self {n : ℕ} (x : Fin n → Bool) :
    receiverPayoff x x = n := by
  simp [receiverPayoff_def]

/-- Coordinatewise accounting inequality $u_R(x, a) + u_S(a) \le n + u_S(x)$. -/
lemma receiverPayoff_add_senderPayoff_le {n : ℕ} (x a : Fin n → Bool) :
    receiverPayoff x a + senderPayoff a ≤ n + senderPayoff x := by
  rw [receiverPayoff_def, senderPayoff_def, senderPayoff_def, ← Finset.sum_add_distrib]
  have hn : (n : ℝ) + ∑ i : Fin n, (if x i then (1 : ℝ) else 0) =
      ∑ i : Fin n, (1 + if x i then (1 : ℝ) else 0) := by
    rw [Finset.sum_add_distrib]; simp
  rw [hn]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  cases hxi : x i <;> cases hai : a i <;> simp

/-! ### Direct obedient signaling schemes -/

/-- A joint distribution `q` over state-action pairs `(x, a)` is a direct signaling scheme for prior
`μ` if its state marginal equals `μ`: $\sum_a q(x, a) = \mu(x)$ for every $x$. -/
def IsDirectScheme {n : ℕ} (μ : PMF (Fin n → Bool))
    (q : PMF ((Fin n → Bool) × (Fin n → Bool))) : Prop :=
  ∀ x : Fin n → Bool, ∑ a : Fin n → Bool, (q (x, a)).toReal = (μ x).toReal

/-- Definitional unfolding of `IsDirectScheme`. -/
lemma isDirectScheme_def {n : ℕ} (μ : PMF (Fin n → Bool))
    (q : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    IsDirectScheme μ q =
      (∀ x : Fin n → Bool, ∑ a : Fin n → Bool, (q (x, a)).toReal = (μ x).toReal) := rfl

/-- Equivalence characterization of `IsDirectScheme`. -/
@[simp, grind =] lemma isDirectScheme_iff {n : ℕ} {μ : PMF (Fin n → Bool)}
    {q : PMF ((Fin n → Bool) × (Fin n → Bool))} :
    IsDirectScheme μ q ↔
      ∀ x : Fin n → Bool, ∑ a : Fin n → Bool, (q (x, a)).toReal = (μ x).toReal := Iff.rfl

/-- Each entry `(q (x, a)).toReal` of a direct scheme is bounded by `(μ x).toReal`. -/
lemma IsDirectScheme.toReal_le_prior {n : ℕ} {μ : PMF (Fin n → Bool)}
    {q : PMF ((Fin n → Bool) × (Fin n → Bool))} (hq : IsDirectScheme μ q)
    (x a : Fin n → Bool) : (q (x, a)).toReal ≤ (μ x).toReal := by
  rw [← hq x]
  exact Finset.single_le_sum (f := fun b ↦ (q (x, b)).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)

/-- Obedience coefficient $C_i(x, a)$: equal to $1/2 - x_i$ if $a_i = 1$, and $x_i - 1/2$ if
$a_i = 0$. -/
noncomputable def obedienceCoeff {n : ℕ} (i : Fin n) (x a : Fin n → Bool) : ℝ :=
  if a i then (1 / 2 - if x i then 1 else 0) else ((if x i then 1 else 0) - 1 / 2)

/-- Definitional unfolding of `obedienceCoeff`. -/
lemma obedienceCoeff_def {n : ℕ} (i : Fin n) (x a : Fin n → Bool) :
    obedienceCoeff i x a =
      if a i then (1 / 2 - if x i then 1 else 0) else ((if x i then 1 else 0) - 1 / 2) := rfl

/-- Evaluation of `obedienceCoeff` when `a i = true`. -/
@[simp, grind =] lemma obedienceCoeff_true {n : ℕ} {i : Fin n} {x a : Fin n → Bool}
    (ha : a i = true) :
    obedienceCoeff i x a = 1 / 2 - if x i then 1 else 0 := by
  simp [obedienceCoeff_def, ha]

/-- Evaluation of `obedienceCoeff` when `a i = false`. -/
@[simp, grind =] lemma obedienceCoeff_false {n : ℕ} {i : Fin n} {x a : Fin n → Bool}
    (ha : a i = false) :
    obedienceCoeff i x a = (if x i then 1 else 0) - 1 / 2 := by
  simp [obedienceCoeff_def, ha]

/-- On matching state and action, `obedienceCoeff i x x = -1 / 2`. -/
@[simp, grind =] lemma obedienceCoeff_self {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    obedienceCoeff i x x = -1 / 2 := by
  cases hxi : x i <;> simp [hxi] <;> norm_num

/-- Algebraic identity $C_i(x, a) = -(2a_i - 1)(x_i - 1/2)$. -/
lemma obedienceCoeff_eq_neg_mul {n : ℕ} (i : Fin n) (x a : Fin n → Bool) :
    obedienceCoeff i x a =
      -((2 * (if a i then (1 : ℝ) else 0) - 1) * ((if x i then 1 else 0) - 1 / 2)) := by
  cases hxi : x i <;> cases hai : a i <;> simp [hxi, hai] <;> norm_num

/-- Weak obedience of recommendation `a` on coordinate `i` under scheme `q`:
$\sum_x q(x, a) C_i(x, a) \le 0$. -/
def IsObedientOn {n : ℕ} (q : PMF ((Fin n → Bool) × (Fin n → Bool)))
    (a : Fin n → Bool) (i : Fin n) : Prop :=
  ∑ x : Fin n → Bool, (q (x, a)).toReal * obedienceCoeff i x a ≤ 0

/-- Definitional unfolding of `IsObedientOn`. -/
lemma isObedientOn_def {n : ℕ} (q : PMF ((Fin n → Bool) × (Fin n → Bool)))
    (a : Fin n → Bool) (i : Fin n) :
    IsObedientOn q a i = (∑ x : Fin n → Bool, (q (x, a)).toReal * obedienceCoeff i x a ≤ 0) := rfl

/-- Equivalence characterization of `IsObedientOn`. -/
@[simp, grind =] lemma isObedientOn_iff {n : ℕ} {q : PMF ((Fin n → Bool) × (Fin n → Bool))}
    {a : Fin n → Bool} {i : Fin n} :
    IsObedientOn q a i ↔ ∑ x : Fin n → Bool, (q (x, a)).toReal * obedienceCoeff i x a ≤ 0 := Iff.rfl

/-- A joint distribution `q` is an obedient direct scheme for `μ` if it is a direct scheme for `μ`
and satisfies weak obedience on every recommended action `a` and coordinate `i`. -/
def IsObedientDirectScheme {n : ℕ} (μ : PMF (Fin n → Bool))
    (q : PMF ((Fin n → Bool) × (Fin n → Bool))) : Prop :=
  IsDirectScheme μ q ∧ ∀ (a : Fin n → Bool) (i : Fin n), IsObedientOn q a i

/-- Definitional unfolding of `IsObedientDirectScheme`. -/
lemma isObedientDirectScheme_def {n : ℕ} (μ : PMF (Fin n → Bool))
    (q : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    IsObedientDirectScheme μ q =
      (IsDirectScheme μ q ∧ ∀ (a : Fin n → Bool) (i : Fin n), IsObedientOn q a i) := rfl

/-- Equivalence characterization of `IsObedientDirectScheme`. -/
@[simp, grind =] lemma isObedientDirectScheme_iff {n : ℕ} {μ : PMF (Fin n → Bool)}
    {q : PMF ((Fin n → Bool) × (Fin n → Bool))} :
    IsObedientDirectScheme μ q ↔
      IsDirectScheme μ q ∧ ∀ (a : Fin n → Bool) (i : Fin n), IsObedientOn q a i := Iff.rfl

/-- Projection to the direct-scheme marginal condition. -/
lemma IsObedientDirectScheme.isDirectScheme {n : ℕ} {μ : PMF (Fin n → Bool)}
    {q : PMF ((Fin n → Bool) × (Fin n → Bool))} (hq : IsObedientDirectScheme μ q) :
    IsDirectScheme μ q := hq.1

/-- Projection to coordinatewise weak obedience. -/
lemma IsObedientDirectScheme.isObedientOn {n : ℕ} {μ : PMF (Fin n → Bool)}
    {q : PMF ((Fin n → Bool) × (Fin n → Bool))} (hq : IsObedientDirectScheme μ q)
    (a : Fin n → Bool) (i : Fin n) : IsObedientOn q a i := hq.2 a i

/-- The truthful full-revelation direct scheme placing mass $\mu(x)$ on $(x, x)$. -/
noncomputable def truthfulScheme {n : ℕ} (μ : PMF (Fin n → Bool)) :
    PMF ((Fin n → Bool) × (Fin n → Bool)) :=
  μ.bind fun x ↦ PMF.pure (x, x)

/-- Evaluation of `truthfulScheme μ` at `(x, a)`. -/
lemma truthfulScheme_apply {n : ℕ} (μ : PMF (Fin n → Bool)) (x a : Fin n → Bool) :
    truthfulScheme μ (x, a) = if a = x then μ x else 0 := by
  classical
  rw [truthfulScheme, PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single x]
  · by_cases ha : a = x
    · subst ha; simp
    · have hne : (x, a) ≠ (x, x) := fun h ↦ ha (Prod.mk.inj h).2
      simp [ha, PMF.pure_apply, hne]
  · intro x' _ hx'
    have hne : (x, a) ≠ (x', x') := fun h ↦ hx' (Prod.mk.inj h).1.symm
    simp [PMF.pure_apply, hne]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- The truthful full-revelation scheme is always an obedient direct scheme. -/
theorem isObedientDirectScheme_truthfulScheme {n : ℕ} (μ : PMF (Fin n → Bool)) :
    IsObedientDirectScheme μ (truthfulScheme μ) := by
  classical
  refine ⟨fun x ↦ ?_, fun a i ↦ ?_⟩
  · rw [Finset.sum_eq_single x]
    · simp [truthfulScheme_apply]
    · intro a _ hax
      simp [truthfulScheme_apply, hax]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · have hsum : ∑ x : Fin n → Bool, (truthfulScheme μ (x, a)).toReal * obedienceCoeff i x a =
        (μ a).toReal * (-1 / 2) := by
      rw [Finset.sum_eq_single a]
      · simp [truthfulScheme_apply]
      · intro x _ hxa
        simp [truthfulScheme_apply, Ne.symm hxa]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [isObedientOn_iff, hsum]
    nlinarith [ENNReal.toReal_nonneg (a := μ a)]

/-- Every prior `μ` admits at least one obedient direct scheme. -/
theorem nonempty_isObedientDirectScheme {n : ℕ} (μ : PMF (Fin n → Bool)) :
    {q | IsObedientDirectScheme μ q}.Nonempty :=
  ⟨truthfulScheme μ, isObedientDirectScheme_truthfulScheme μ⟩

/-! ### Expected utilities, optimal values, and prior summaries -/

/-- Expected receiver utility $R(q) = \sum_{x, a} q(x, a) u_R(x, a)$ of a scheme `q`. -/
def receiverUtility {n : ℕ} (q : PMF ((Fin n → Bool) × (Fin n → Bool))) : ℝ :=
  ∑ p : (Fin n → Bool) × (Fin n → Bool), (q p).toReal * receiverPayoff p.1 p.2

/-- Definitional unfolding of `receiverUtility`. -/
lemma receiverUtility_def {n : ℕ} (q : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    receiverUtility q =
      ∑ p : (Fin n → Bool) × (Fin n → Bool), (q p).toReal * receiverPayoff p.1 p.2 := rfl

/-- Expected sender utility $S(q) = \sum_{x, a} q(x, a) u_S(a)$ of a scheme `q`. -/
def senderUtility {n : ℕ} (q : PMF ((Fin n → Bool) × (Fin n → Bool))) : ℝ :=
  ∑ p : (Fin n → Bool) × (Fin n → Bool), (q p).toReal * senderPayoff p.2

/-- Definitional unfolding of `senderUtility`. -/
lemma senderUtility_def {n : ℕ} (q : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    senderUtility q =
      ∑ p : (Fin n → Bool) × (Fin n → Bool), (q p).toReal * senderPayoff p.2 := rfl

/-- Receiver utility is nonnegative. -/
lemma receiverUtility_nonneg {n : ℕ} (q : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    0 ≤ receiverUtility q := by
  rw [receiverUtility_def]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg ENNReal.toReal_nonneg (receiverPayoff_nonneg _ _)

/-- Receiver utility is at most `n`. -/
lemma receiverUtility_le {n : ℕ} (q : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    receiverUtility q ≤ n := by
  rw [receiverUtility_def]
  calc ∑ p : (Fin n → Bool) × (Fin n → Bool), (q p).toReal * receiverPayoff p.1 p.2
      ≤ ∑ p : (Fin n → Bool) × (Fin n → Bool), (q p).toReal * (n : ℝ) :=
        Finset.sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_left (receiverPayoff_le p.1 p.2) ENNReal.toReal_nonneg
    _ = (∑ p : (Fin n → Bool) × (Fin n → Bool), (q p).toReal) * (n : ℝ) :=
        (Finset.sum_mul _ _ _).symm
    _ = n := by rw [PMF.sum_toReal_eq_one, one_mul]

/-- Sender utility is nonnegative. -/
lemma senderUtility_nonneg {n : ℕ} (q : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    0 ≤ senderUtility q := by
  rw [senderUtility_def]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg ENNReal.toReal_nonneg (senderPayoff_nonneg _)

/-- Sender utility is at most `n`. -/
lemma senderUtility_le {n : ℕ} (q : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    senderUtility q ≤ n := by
  rw [senderUtility_def]
  calc ∑ p : (Fin n → Bool) × (Fin n → Bool), (q p).toReal * senderPayoff p.2
      ≤ ∑ p : (Fin n → Bool) × (Fin n → Bool), (q p).toReal * (n : ℝ) :=
        Finset.sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_left (senderPayoff_le p.2) ENNReal.toReal_nonneg
    _ = (∑ p : (Fin n → Bool) × (Fin n → Bool), (q p).toReal) * (n : ℝ) :=
        (Finset.sum_mul _ _ _).symm
    _ = n := by rw [PMF.sum_toReal_eq_one, one_mul]

/-- Sender optimal value $S^*(\mu) = \max_{q \text{ obedient direct}} S(q)$. -/
noncomputable def senderOptVal {n : ℕ} (μ : PMF (Fin n → Bool)) : ℝ :=
  sSup (senderUtility '' {q | IsObedientDirectScheme μ q})

/-- Definitional unfolding of `senderOptVal`. -/
lemma senderOptVal_def {n : ℕ} (μ : PMF (Fin n → Bool)) :
    senderOptVal μ = sSup (senderUtility '' {q | IsObedientDirectScheme μ q}) := rfl

/-- Receiver maximum utility $R_{\max}(\mu) = \max \{R(q) : q \text{ obedient direct},
S(q) = S^*(\mu)\}$ among sender-optimal schemes. -/
noncomputable def receiverMaxVal {n : ℕ} (μ : PMF (Fin n → Bool)) : ℝ :=
  sSup (receiverUtility '' {q | IsObedientDirectScheme μ q ∧ senderUtility q = senderOptVal μ})

/-- Definitional unfolding of `receiverMaxVal`. -/
lemma receiverMaxVal_def {n : ℕ} (μ : PMF (Fin n → Bool)) :
    receiverMaxVal μ =
      sSup (receiverUtility ''
        {q | IsObedientDirectScheme μ q ∧ senderUtility q = senderOptVal μ}) := rfl

/-- Upper bound on the image of `senderUtility` over obedient direct schemes. -/
lemma bddAbove_image_senderUtility {n : ℕ} (μ : PMF (Fin n → Bool)) :
    BddAbove (senderUtility '' {q | IsObedientDirectScheme μ q}) :=
  ⟨n, by rintro _ ⟨q, _, rfl⟩; exact senderUtility_le q⟩

/-- Every obedient direct scheme `q` satisfies `senderUtility q ≤ senderOptVal μ`. -/
lemma senderUtility_le_senderOptVal {n : ℕ} {μ : PMF (Fin n → Bool)}
    {q : PMF ((Fin n → Bool) × (Fin n → Bool))} (hq : IsObedientDirectScheme μ q) :
    senderUtility q ≤ senderOptVal μ :=
  le_csSup (bddAbove_image_senderUtility μ) ⟨q, hq, rfl⟩

/-- Compactness of the set of real-valued obedient direct scheme weight tables for `μ`. -/
private lemma isCompact_obedientTable {n : ℕ} (μ : PMF (Fin n → Bool)) :
    IsCompact {v : (Fin n → Bool) × (Fin n → Bool) → ℝ |
      (∀ p, 0 ≤ v p) ∧
      (∀ x, ∑ a, v (x, a) = (μ x).toReal) ∧
      (∀ a i, ∑ x, v (x, a) * obedienceCoeff i x a ≤ 0)} := by
  let S : Set ((Fin n → Bool) × (Fin n → Bool) → ℝ) := {v |
    (∀ p, 0 ≤ v p) ∧
    (∀ x, ∑ a, v (x, a) = (μ x).toReal) ∧
    (∀ a i, ∑ x, v (x, a) * obedienceCoeff i x a ≤ 0)}
  have hclosed : IsClosed S := by
    have h1 : IsClosed {v : (Fin n → Bool) × (Fin n → Bool) → ℝ | ∀ p, 0 ≤ v p} := by
      have heq : {v : (Fin n → Bool) × (Fin n → Bool) → ℝ | ∀ p, 0 ≤ v p} =
          ⋂ p, {v | 0 ≤ v p} := by ext; simp
      rw [heq]
      exact isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)
    have h2 : IsClosed {v : (Fin n → Bool) × (Fin n → Bool) → ℝ |
        ∀ x, ∑ a, v (x, a) = (μ x).toReal} := by
      have heq : {v : (Fin n → Bool) × (Fin n → Bool) → ℝ |
          ∀ x, ∑ a, v (x, a) = (μ x).toReal} =
          ⋂ x, {v | ∑ a, v (x, a) = (μ x).toReal} := by ext; simp
      rw [heq]
      exact isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {v : (Fin n → Bool) × (Fin n → Bool) → ℝ |
        ∀ a i, ∑ x, v (x, a) * obedienceCoeff i x a ≤ 0} := by
      have heq : {v : (Fin n → Bool) × (Fin n → Bool) → ℝ |
          ∀ a i, ∑ x, v (x, a) * obedienceCoeff i x a ≤ 0} =
          ⋂ a, ⋂ i, {v | ∑ x, v (x, a) * obedienceCoeff i x a ≤ 0} := by ext; simp
      rw [heq]
      exact isClosed_iInter fun a ↦ isClosed_iInter fun i ↦
        isClosed_le (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  have hsub : S ⊆ Set.Icc (0 : (Fin n → Bool) × (Fin n → Bool) → ℝ) (fun _ ↦ 1) := by
    intro v hv
    refine ⟨fun p ↦ hv.1 p, fun p ↦ ?_⟩
    calc v p = v (p.1, p.2) := rfl
      _ ≤ ∑ a, v (p.1, a) :=
          Finset.single_le_sum (fun b _ ↦ hv.1 (p.1, b)) (Finset.mem_univ p.2)
      _ = (μ p.1).toReal := hv.2.1 p.1
      _ ≤ ∑ x, (μ x).toReal :=
          Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ p.1)
      _ = 1 := PMF.sum_toReal_eq_one μ
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

private lemma isProbDist_of_mem_obedientTable {n : ℕ} {μ : PMF (Fin n → Bool)}
    {v : (Fin n → Bool) × (Fin n → Bool) → ℝ}
    (hv : v ∈ {v : (Fin n → Bool) × (Fin n → Bool) → ℝ |
      (∀ p, 0 ≤ v p) ∧
      (∀ x, ∑ a, v (x, a) = (μ x).toReal) ∧
      (∀ a i, ∑ x, v (x, a) * obedienceCoeff i x a ≤ 0)}) :
    ProbabilityTheory.IsProbDist v := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨hv.1, ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [hv.2.1]
  exact PMF.sum_toReal_eq_one μ

private lemma isObedientDirectScheme_toPMF {n : ℕ} {μ : PMF (Fin n → Bool)}
    {v : (Fin n → Bool) × (Fin n → Bool) → ℝ}
    (hv : v ∈ {v : (Fin n → Bool) × (Fin n → Bool) → ℝ |
      (∀ p, 0 ≤ v p) ∧
      (∀ x, ∑ a, v (x, a) = (μ x).toReal) ∧
      (∀ a i, ∑ x, v (x, a) * obedienceCoeff i x a ≤ 0)}) :
    IsObedientDirectScheme μ (isProbDist_of_mem_obedientTable hv).toPMF := by
  refine ⟨fun x ↦ ?_, fun a i ↦ ?_⟩
  · simp_rw [ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
    exact hv.2.1 x
  · rw [isObedientOn_iff]
    simp_rw [ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
    exact hv.2.2 a i

/-- Attainment of the sender's maximum value $S^*(\mu)$ by an obedient direct scheme. -/
theorem exists_isSenderOptimal {n : ℕ} (μ : PMF (Fin n → Bool)) :
    ∃ q : PMF ((Fin n → Bool) × (Fin n → Bool)),
      IsObedientDirectScheme μ q ∧ senderUtility q = senderOptVal μ := by
  let S := {v : (Fin n → Bool) × (Fin n → Bool) → ℝ |
    (∀ p, 0 ≤ v p) ∧
    (∀ x, ∑ a, v (x, a) = (μ x).toReal) ∧
    (∀ a i, ∑ x, v (x, a) * obedienceCoeff i x a ≤ 0)}
  have hne : S.Nonempty := ⟨(truthfulScheme μ).toProbDist,
    fun p ↦ ENNReal.toReal_nonneg,
    (isObedientDirectScheme_truthfulScheme μ).1,
    (isObedientDirectScheme_truthfulScheme μ).2⟩
  have hcont : ContinuousOn (fun v : (Fin n → Bool) × (Fin n → Bool) → ℝ ↦
      ∑ p, v p * senderPayoff p.2) S := by fun_prop
  obtain ⟨v, hvS, hvmax⟩ := (isCompact_obedientTable μ).exists_isMaxOn hne hcont
  let q := (isProbDist_of_mem_obedientTable hvS).toPMF
  have hq : IsObedientDirectScheme μ q := isObedientDirectScheme_toPMF hvS
  have hSq : senderUtility q = ∑ p, v p * senderPayoff p.2 := by
    change ∑ p, ((isProbDist_of_mem_obedientTable hvS).toPMF p).toReal * senderPayoff p.2 = _
    simp_rw [ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
  have hgreat : IsGreatest (senderUtility '' {q' | IsObedientDirectScheme μ q'})
      (senderUtility q) := by
    refine ⟨⟨q, hq, rfl⟩, ?_⟩
    rintro _ ⟨q', hq', rfl⟩
    have hq'S : q'.toProbDist ∈ S := ⟨fun _ ↦ ENNReal.toReal_nonneg, hq'.1, hq'.2⟩
    rw [hSq]
    exact hvmax hq'S
  exact ⟨q, hq, hgreat.csSup_eq.symm⟩

/-- Upper bound on the image of `receiverUtility` over sender-optimal obedient direct schemes. -/
lemma bddAbove_image_receiverUtility {n : ℕ} (μ : PMF (Fin n → Bool)) :
    BddAbove (receiverUtility ''
      {q | IsObedientDirectScheme μ q ∧ senderUtility q = senderOptVal μ}) :=
  ⟨n, by rintro _ ⟨q, _, rfl⟩; exact receiverUtility_le q⟩

/-- Every sender-optimal obedient direct scheme `q` satisfies
`receiverUtility q ≤ receiverMaxVal μ`. -/
lemma receiverUtility_le_receiverMaxVal {n : ℕ} {μ : PMF (Fin n → Bool)}
    {q : PMF ((Fin n → Bool) × (Fin n → Bool))} (hq : IsObedientDirectScheme μ q)
    (hopt : senderUtility q = senderOptVal μ) :
    receiverUtility q ≤ receiverMaxVal μ :=
  le_csSup (bddAbove_image_receiverUtility μ) ⟨q, ⟨hq, hopt⟩, rfl⟩

/-- Attainment of the receiver's maximum value $R_{\max}(\mu)$ among sender-optimal schemes. -/
theorem exists_isReceiverMaxOptimal {n : ℕ} (μ : PMF (Fin n → Bool)) :
    ∃ q : PMF ((Fin n → Bool) × (Fin n → Bool)),
      IsObedientDirectScheme μ q ∧
      senderUtility q = senderOptVal μ ∧
      receiverUtility q = receiverMaxVal μ := by
  let S := {v : (Fin n → Bool) × (Fin n → Bool) → ℝ |
    (∀ p, 0 ≤ v p) ∧
    (∀ x, ∑ a, v (x, a) = (μ x).toReal) ∧
    (∀ a i, ∑ x, v (x, a) * obedienceCoeff i x a ≤ 0)}
  let Sopt := S ∩ {v | ∑ p, v p * senderPayoff p.2 = senderOptVal μ}
  obtain ⟨q₀, hq₀, hSq₀⟩ := exists_isSenderOptimal μ
  have hne : Sopt.Nonempty := ⟨q₀.toProbDist,
    ⟨fun _ ↦ ENNReal.toReal_nonneg, hq₀.1, hq₀.2⟩, hSq₀⟩
  have hclosed_opt : IsClosed {v : (Fin n → Bool) × (Fin n → Bool) → ℝ |
      ∑ p, v p * senderPayoff p.2 = senderOptVal μ} :=
    isClosed_eq (by fun_prop) continuous_const
  have hcomp : IsCompact Sopt := (isCompact_obedientTable μ).inter_right hclosed_opt
  have hcont : ContinuousOn (fun v : (Fin n → Bool) × (Fin n → Bool) → ℝ ↦
      ∑ p, v p * receiverPayoff p.1 p.2) Sopt := by fun_prop
  obtain ⟨v, hvSopt, hvmax⟩ := hcomp.exists_isMaxOn hne hcont
  let q := (isProbDist_of_mem_obedientTable hvSopt.1).toPMF
  have hq : IsObedientDirectScheme μ q := isObedientDirectScheme_toPMF hvSopt.1
  have hSq : senderUtility q = senderOptVal μ := by
    change ∑ p, ((isProbDist_of_mem_obedientTable hvSopt.1).toPMF p).toReal * senderPayoff p.2 = _
    simp_rw [ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
    exact hvSopt.2
  have hRq : receiverUtility q = ∑ p, v p * receiverPayoff p.1 p.2 := by
    change ∑ p,
      ((isProbDist_of_mem_obedientTable hvSopt.1).toPMF p).toReal * receiverPayoff p.1 p.2 = _
    simp_rw [ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
  have hgreat : IsGreatest (receiverUtility ''
      {q' | IsObedientDirectScheme μ q' ∧ senderUtility q' = senderOptVal μ})
      (receiverUtility q) := by
    refine ⟨⟨q, ⟨hq, hSq⟩, rfl⟩, ?_⟩
    rintro _ ⟨q', ⟨hq', hSq'⟩, rfl⟩
    have hq'Sopt : q'.toProbDist ∈ Sopt :=
      ⟨⟨fun _ ↦ ENNReal.toReal_nonneg, hq'.1, hq'.2⟩, hSq'⟩
    rw [hRq]
    exact hvmax hq'Sopt
  exact ⟨q, hq, hSq, hgreat.csSup_eq.symm⟩

/-- `senderOptVal μ` is nonnegative. -/
lemma senderOptVal_nonneg {n : ℕ} (μ : PMF (Fin n → Bool)) : 0 ≤ senderOptVal μ := by
  obtain ⟨q, _, hSq⟩ := exists_isSenderOptimal μ
  rw [← hSq]
  exact senderUtility_nonneg q

/-- `senderOptVal μ` is at most `n`. -/
lemma senderOptVal_le {n : ℕ} (μ : PMF (Fin n → Bool)) : senderOptVal μ ≤ n := by
  obtain ⟨q, _, hSq⟩ := exists_isSenderOptimal μ
  rw [← hSq]
  exact senderUtility_le q

/-- `receiverMaxVal μ` is nonnegative. -/
lemma receiverMaxVal_nonneg {n : ℕ} (μ : PMF (Fin n → Bool)) : 0 ≤ receiverMaxVal μ := by
  obtain ⟨q, _, _, hRq⟩ := exists_isReceiverMaxOptimal μ
  rw [← hRq]
  exact receiverUtility_nonneg q

/-- `receiverMaxVal μ` is at most `n`. -/
lemma receiverMaxVal_le {n : ℕ} (μ : PMF (Fin n → Bool)) : receiverMaxVal μ ≤ n := by
  obtain ⟨q, _, _, hRq⟩ := exists_isReceiverMaxOptimal μ
  rw [← hRq]
  exact receiverUtility_le q

/-! ### Prior marginals, summary quantities, and independent product prior -/

/-- Coordinate marginal $p_i(D) = \Pr_D[X_i = 1]$. -/
def bitMarginal {n : ℕ} (D : PMF (Fin n → Bool)) (i : Fin n) : ℝ :=
  ∑ x : Fin n → Bool, if x i then (D x).toReal else 0

/-- Definitional unfolding of `bitMarginal`. -/
lemma bitMarginal_def {n : ℕ} (D : PMF (Fin n → Bool)) (i : Fin n) :
    bitMarginal D i = ∑ x : Fin n → Bool, if x i then (D x).toReal else 0 := rfl

/-- Coordinate marginals are nonnegative. -/
lemma bitMarginal_nonneg {n : ℕ} (D : PMF (Fin n → Bool)) (i : Fin n) :
    0 ≤ bitMarginal D i := by
  rw [bitMarginal_def]
  exact Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Coordinate marginals are at most `1`. -/
lemma bitMarginal_le_one {n : ℕ} (D : PMF (Fin n → Bool)) (i : Fin n) :
    bitMarginal D i ≤ 1 := by
  rw [bitMarginal_def]
  calc ∑ x : Fin n → Bool, (if x i then (D x).toReal else 0)
      ≤ ∑ x : Fin n → Bool, (D x).toReal :=
        Finset.sum_le_sum fun x _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    _ = 1 := PMF.sum_toReal_eq_one D

/-- Complement marginal identity $\sum_x \mathbf{1}\{x_i = 0\} D(x) = 1 - p_i(D)$. -/
lemma sum_not_bitMarginal {n : ℕ} (D : PMF (Fin n → Bool)) (i : Fin n) :
    (∑ x : Fin n → Bool, if x i then 0 else (D x).toReal) = 1 - bitMarginal D i := by
  have hadd : (∑ x : Fin n → Bool, if x i then (D x).toReal else 0) +
      (∑ x : Fin n → Bool, if x i then 0 else (D x).toReal) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ x : Fin n → Bool,
        (if x i then (D x).toReal else 0) + (if x i then 0 else (D x).toReal) = (D x).toReal := by
      intro x; by_cases hx : x i <;> simp [hx]
    simp_rw [hpt]
    exact PMF.sum_toReal_eq_one D
  rw [bitMarginal_def]
  linarith

/-- Prior expected number of $1$-coordinates $P(D) = \sum_{i=1}^n p_i(D)$. -/
def expectedOnes {n : ℕ} (D : PMF (Fin n → Bool)) : ℝ :=
  ∑ i : Fin n, bitMarginal D i

/-- Definitional unfolding of `expectedOnes`. -/
lemma expectedOnes_def {n : ℕ} (D : PMF (Fin n → Bool)) :
    expectedOnes D = ∑ i : Fin n, bitMarginal D i := rfl

/-- `expectedOnes D` is nonnegative. -/
lemma expectedOnes_nonneg {n : ℕ} (D : PMF (Fin n → Bool)) : 0 ≤ expectedOnes D :=
  Finset.sum_nonneg fun i _ ↦ bitMarginal_nonneg D i

/-- `expectedOnes D` is at most `n`. -/
lemma expectedOnes_le {n : ℕ} (D : PMF (Fin n → Bool)) : expectedOnes D ≤ n := by
  rw [expectedOnes_def]
  calc ∑ i : Fin n, bitMarginal D i ≤ ∑ _ : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ bitMarginal_le_one D i
    _ = n := by simp

/-- Coordinatewise sender upper envelope $M(D) = \sum_{i=1}^n \min\{1, 2 p_i(D)\}$. -/
def senderCoordEnvelope {n : ℕ} (D : PMF (Fin n → Bool)) : ℝ :=
  ∑ i : Fin n, min 1 (2 * bitMarginal D i)

/-- Definitional unfolding of `senderCoordEnvelope`. -/
lemma senderCoordEnvelope_def {n : ℕ} (D : PMF (Fin n → Bool)) :
    senderCoordEnvelope D = ∑ i : Fin n, min 1 (2 * bitMarginal D i) := rfl

/-- `senderCoordEnvelope D` is nonnegative. -/
lemma senderCoordEnvelope_nonneg {n : ℕ} (D : PMF (Fin n → Bool)) : 0 ≤ senderCoordEnvelope D := by
  rw [senderCoordEnvelope_def]
  exact Finset.sum_nonneg fun i _ ↦ le_min zero_le_one (by linarith [bitMarginal_nonneg D i])

/-- `senderCoordEnvelope D` is at most `n`. -/
lemma senderCoordEnvelope_le {n : ℕ} (D : PMF (Fin n → Bool)) : senderCoordEnvelope D ≤ n := by
  rw [senderCoordEnvelope_def]
  calc ∑ i : Fin n, min 1 (2 * bitMarginal D i) ≤ ∑ _ : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ min_le_left _ _
    _ = n := by simp

/-- `expectedOnes D ≤ senderCoordEnvelope D`. -/
lemma expectedOnes_le_senderCoordEnvelope {n : ℕ} (D : PMF (Fin n → Bool)) :
    expectedOnes D ≤ senderCoordEnvelope D := by
  rw [expectedOnes_def, senderCoordEnvelope_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact le_min (bitMarginal_le_one D i) (by linarith [bitMarginal_nonneg D i])

/-- Receiver prior-only utility $R_0(D) = \sum_{i=1}^n \max\{p_i(D), 1 - p_i(D)\}$. -/
def priorReceiverUtility {n : ℕ} (D : PMF (Fin n → Bool)) : ℝ :=
  ∑ i : Fin n, max (bitMarginal D i) (1 - bitMarginal D i)

/-- Definitional unfolding of `priorReceiverUtility`. -/
lemma priorReceiverUtility_def {n : ℕ} (D : PMF (Fin n → Bool)) :
    priorReceiverUtility D = ∑ i : Fin n, max (bitMarginal D i) (1 - bitMarginal D i) := rfl

/-- Receiver prior-only utility satisfies $R_0(D) \ge n / 2$. -/
lemma half_mul_le_priorReceiverUtility {n : ℕ} (D : PMF (Fin n → Bool)) :
    (n : ℝ) / 2 ≤ priorReceiverUtility D := by
  rw [priorReceiverUtility_def]
  have hsum : (n : ℝ) / 2 = ∑ _ : Fin n, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
  rw [hsum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hp : bitMarginal D i ≤ 1 / 2
  · exact le_trans (by linarith) (le_max_right _ _)
  · exact le_trans (by linarith) (le_max_left _ _)

/-- Receiver prior-only utility is strictly positive when `1 ≤ n`. -/
lemma priorReceiverUtility_pos {n : ℕ} (hn : 1 ≤ n) (D : PMF (Fin n → Bool)) :
    0 < priorReceiverUtility D := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  linarith [half_mul_le_priorReceiverUtility D]

/-- Probability distribution proof for a Bernoulli law on `Bool`. -/
lemma isProbDist_bernoulliBool {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.IsProbDist (fun b : Bool ↦ if b then p else 1 - p) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun b ↦ by cases b <;> simp <;> linarith, ?_⟩
  simp

/-- Bernoulli `PMF Bool` with success probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliBoolPMF {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  (isProbDist_bernoulliBool hp0 hp1).toPMF

/-- Pointwise evaluation of `(bernoulliBoolPMF hp0 hp1 b).toReal`. -/
@[simp, grind =] lemma toReal_bernoulliBoolPMF_apply {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : Bool) :
    (bernoulliBoolPMF hp0 hp1 b).toReal = if b then p else 1 - p := by
  rw [bernoulliBoolPMF]
  exact ProbabilityTheory.IsProbDist.toReal_toPMF_apply _ b

/-- Independent product prior $\pi_\mu = \bigotimes_{i=1}^n \mathrm{Bernoulli}(p_i(\mu))$ with the
same coordinate marginals as `μ`. -/
noncomputable def productPrior {n : ℕ} (μ : PMF (Fin n → Bool)) : PMF (Fin n → Bool) :=
  PMF.pi fun i ↦ bernoulliBoolPMF (bitMarginal_nonneg μ i) (bitMarginal_le_one μ i)

/-- Definitional unfolding of `productPrior`. -/
lemma productPrior_def {n : ℕ} (μ : PMF (Fin n → Bool)) :
    productPrior μ =
      PMF.pi fun i ↦ bernoulliBoolPMF (bitMarginal_nonneg μ i) (bitMarginal_le_one μ i) := rfl

/-- Pointwise evaluation of `productPrior μ` at a state `x`. -/
lemma productPrior_apply_toReal {n : ℕ} (μ : PMF (Fin n → Bool)) (x : Fin n → Bool) :
    (productPrior μ x).toReal =
      ∏ i : Fin n, if x i then bitMarginal μ i else (1 - bitMarginal μ i) := by
  rw [productPrior_def, PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [toReal_bernoulliBoolPMF_apply]

/-- Coordinate marginals of `productPrior μ` coincide with those of `μ`. -/
@[simp, grind =] lemma bitMarginal_productPrior {n : ℕ} (μ : PMF (Fin n → Bool)) (i : Fin n) :
    bitMarginal (productPrior μ) i = bitMarginal μ i := by
  rw [bitMarginal_def]
  simp_rw [productPrior_apply_toReal]
  let f : Fin n → Bool → ℝ := fun j b ↦
    if j = i then (if b then bitMarginal μ i else 0)
    else (if b then bitMarginal μ j else 1 - bitMarginal μ j)
  have hterm : ∀ x : Fin n → Bool,
      (if x i then ∏ j : Fin n, (if x j then bitMarginal μ j else (1 - bitMarginal μ j))
        else 0) = ∏ j : Fin n, f j (x j) := by
    intro x
    by_cases hxi : x i
    · simp only [hxi, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [f, ↓reduceIte, hxi]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hji]
    · simp only [hxi, Bool.false_eq_true, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hxi])
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : ∑ b : Bool, f i b = bitMarginal μ i := by simp [f]
  have hrest : ∏ j ∈ Finset.univ.erase i, ∑ b : Bool, f j b = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [f, hji]
  rw [hi, hrest, mul_one]

/-- `expectedOnes (productPrior μ) = expectedOnes μ`. -/
@[simp, grind =] lemma expectedOnes_productPrior {n : ℕ} (μ : PMF (Fin n → Bool)) :
    expectedOnes (productPrior μ) = expectedOnes μ := by
  simp [expectedOnes_def]

/-- `senderCoordEnvelope (productPrior μ) = senderCoordEnvelope μ`. -/
@[simp, grind =] lemma senderCoordEnvelope_productPrior {n : ℕ} (μ : PMF (Fin n → Bool)) :
    senderCoordEnvelope (productPrior μ) = senderCoordEnvelope μ := by
  simp [senderCoordEnvelope_def]

/-- `priorReceiverUtility (productPrior μ) = priorReceiverUtility μ`. -/
@[simp, grind =] lemma priorReceiverUtility_productPrior {n : ℕ} (μ : PMF (Fin n → Bool)) :
    priorReceiverUtility (productPrior μ) = priorReceiverUtility μ := by
  simp [priorReceiverUtility_def]

end

end Papers.arxiv_2606_22226

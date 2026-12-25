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

public import Papers.arxiv_2606_22226.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Basic Accounting and the Universal Receiver-Utility Upper Bound

Formalization of Sections 4.1 and 4.2 of Yachbes and Tardos (`arXiv:2606.22226v1`):

- `Papers.arxiv_2606_22226.prior_utility_identity`: exact accounting identity
  $R_0(\mu) = n + P(\mu) - M(\mu)$ connecting receiver prior-only utility, expected $1$-count,
  and the coordinatewise sender envelope.
- `Papers.arxiv_2606_22226.sender_receiver_tradeoff`: payoff conservation inequality
  $R(q) + S(q) \le n + P(\mu)$ for every obedient direct scheme $q$.
- `Papers.arxiv_2606_22226.senderUtility_le_senderCoordEnvelope` and
  `Papers.arxiv_2606_22226.sender_coordinate_upper_bound`: coordinatewise upper bound
  $S^*(\mu) \le M(\mu)$.
- `Papers.arxiv_2606_22226.orScheme`, `Papers.arxiv_2606_22226.isObedientDirectScheme_orScheme`,
  `Papers.arxiv_2606_22226.senderUtility_orScheme`, and
  `Papers.arxiv_2606_22226.or_scheme_lower_bound`: construction of the OR signaling scheme
  $q^{\mathrm{OR}}$ ($a = X \vee Y$ for independent $Y \sim \mu$), verification of obedience,
  explicit formula $S(q^{\mathrm{OR}}) = \sum_{i=1}^n (2p_i(\mu) - p_i(\mu)^2)$, and lower bound
  $S^*(\mu) \ge (M(\mu) + P(\mu)) / 2$.
- `Papers.arxiv_2606_22226.universal_upper_bound`: universal receiver-utility upper bounds
  $R_{\max}(\mu) \le (n + R_0(\mu)) / 2$ and $R_{\max}(\mu) / R_0(\mu) \le 3 / 2$ for every
  prior $\mu$ on $\{0, 1\}^n$.

## Source correspondence

Compiled source: `main.tex` (`arXiv:2606.22226v1`):
- Section 4.1 (Basic Accounting, lines 304–380): `prior_utility_identity`,
  `sender_receiver_tradeoff`, `senderUtility_le_senderCoordEnvelope`,
  `sender_coordinate_upper_bound`.
- Section 4.2 (Universal Upper Bound, lines 381–478): `orScheme`,
  `isObedientDirectScheme_orScheme`, `senderUtility_orScheme`, `or_scheme_lower_bound`,
  `universal_upper_bound`, `receiverMaxVal_le_half_add_priorReceiverUtility`,
  `receiverMaxVal_div_priorReceiverUtility_le`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_22226

public section

/-! ### Basic accounting identities and bounds -/

/-- Coordinatewise identity $\max\{p, 1 - p\} = 1 + p - \min\{1, 2p\}$ on $\mathbb{R}$. -/
private lemma max_one_sub_eq_one_add_sub_min (p : ℝ) :
    max p (1 - p) = 1 + p - min 1 (2 * p) := by
  by_cases hp : p ≤ 1 / 2
  · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    linarith
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    linarith

/-- Prior utility identity $R_0(\mu) = n + P(\mu) - M(\mu)$ for every prior $\mu$. -/
theorem prior_utility_identity {n : ℕ} (μ : PMF (Fin n → Bool)) :
    priorReceiverUtility μ = n + expectedOnes μ - senderCoordEnvelope μ := by
  rw [priorReceiverUtility_def, expectedOnes_def, senderCoordEnvelope_def]
  have hn : (n : ℝ) = ∑ _ : Fin n, (1 : ℝ) := by simp
  rw [hn, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ max_one_sub_eq_one_add_sub_min (bitMarginal μ i)

/-- Expected $1$-count $P(\mu)$ expressed as the prior expectation $\sum_x \mu(x) u_S(x)$. -/
private lemma expectedOnes_eq_sum_senderPayoff {n : ℕ} (μ : PMF (Fin n → Bool)) :
    expectedOnes μ = ∑ x : Fin n → Bool, (μ x).toReal * senderPayoff x := by
  rw [expectedOnes_def]
  simp_rw [bitMarginal_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [senderPayoff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i <;> simp [hxi]

/-- Sender-receiver tradeoff $R(q) + S(q) \le n + P(\mu)$ for every obedient direct scheme `q`. -/
theorem sender_receiver_tradeoff {n : ℕ} {μ : PMF (Fin n → Bool)}
    {q : PMF ((Fin n → Bool) × (Fin n → Bool))} (hq : IsObedientDirectScheme μ q) :
    receiverUtility q + senderUtility q ≤ n + expectedOnes μ := by
  rw [receiverUtility_def, senderUtility_def, ← Finset.sum_add_distrib]
  have hsum_le :
      (∑ p : (Fin n → Bool) × (Fin n → Bool),
        ((q p).toReal * receiverPayoff p.1 p.2 + (q p).toReal * senderPayoff p.2)) ≤
      ∑ p : (Fin n → Bool) × (Fin n → Bool), (q p).toReal * (n + senderPayoff p.1) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (receiverPayoff_add_senderPayoff_le p.1 p.2) ENNReal.toReal_nonneg
  refine hsum_le.trans ?_
  rw [Fintype.sum_prod_type]
  have hrow : ∀ x : Fin n → Bool,
      (∑ a : Fin n → Bool, (q (x, a)).toReal * ((n : ℝ) + senderPayoff x)) =
      (μ x).toReal * n + (μ x).toReal * senderPayoff x := by
    intro x
    rw [← Finset.sum_mul, hq.isDirectScheme x, mul_add]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one μ, one_mul,
    expectedOnes_eq_sum_senderPayoff μ]

/-- Decomposition of expected sender utility into coordinate recommendation probabilities
$S(q) = \sum_{i=1}^n \Pr_q[A_i = 1]$. -/
private lemma senderUtility_eq_sum_coord {n : ℕ}
    (q : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    senderUtility q =
      ∑ i : Fin n, ∑ p : (Fin n → Bool) × (Fin n → Bool), if p.2 i then (q p).toReal else 0 := by
  rw [senderUtility_def]
  simp_rw [senderPayoff_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hai : p.2 i <;> simp [hai]

/-- Pointwise identity relating the obedience term $q(x, a) C_i(x, a)$ to $\mathbf{1}\{a_i = 1\}$
and $\mathbf{1}\{a_i = 1 \wedge x_i = 1\}$. -/
private lemma mul_obedienceCoeff_eq_of_true {n : ℕ}
    {q : PMF ((Fin n → Bool) × (Fin n → Bool))} {a x : Fin n → Bool} {i : Fin n}
    (hai : a i = true) :
    (q (x, a)).toReal * obedienceCoeff i x a =
      (1 / 2 : ℝ) * (if a i then (q (x, a)).toReal else 0) -
        (if a i && x i then (q (x, a)).toReal else 0) := by
  rw [obedienceCoeff_true hai]
  by_cases hxi : x i <;> simp [hai, hxi] <;> ring

/-- Weak obedience on coordinate `i` yields $\frac{1}{2}\Pr_q[A_i = 1, A = a] \le
\Pr_q[X_i = 1, A_i = 1, A = a]$ for every recommended action `a`. -/
private lemma half_prob_action_le_joint {n : ℕ} {μ : PMF (Fin n → Bool)}
    {q : PMF ((Fin n → Bool) × (Fin n → Bool))} (hq : IsObedientDirectScheme μ q)
    (a : Fin n → Bool) (i : Fin n) :
    (1 / 2 : ℝ) * (∑ x : Fin n → Bool, if a i then (q (x, a)).toReal else 0) ≤
      ∑ x : Fin n → Bool, if a i && x i then (q (x, a)).toReal else 0 := by
  by_cases hai : a i
  · have hob := hq.isObedientOn a i
    rw [isObedientOn_iff] at hob
    simp_rw [mul_obedienceCoeff_eq_of_true hai] at hob
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hob
    linarith
  · simp [hai]

/-- Coordinate recommendation probability bound $\Pr_q[A_i = 1] \le 2 p_i(\mu)$ for any obedient
direct scheme `q`. -/
private lemma prob_action_coord_le_two_mul_bitMarginal {n : ℕ} {μ : PMF (Fin n → Bool)}
    {q : PMF ((Fin n → Bool) × (Fin n → Bool))} (hq : IsObedientDirectScheme μ q)
    (i : Fin n) :
    (∑ p : (Fin n → Bool) × (Fin n → Bool), if p.2 i then (q p).toReal else 0) ≤
      2 * bitMarginal μ i := by
  have hhalf :
      (1 / 2 : ℝ) * (∑ p : (Fin n → Bool) × (Fin n → Bool), if p.2 i then (q p).toReal else 0) ≤
      bitMarginal μ i := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    calc ∑ a : Fin n → Bool,
          (1 / 2 : ℝ) * (∑ x : Fin n → Bool, if a i then (q (x, a)).toReal else 0)
        ≤ ∑ a : Fin n → Bool, ∑ x : Fin n → Bool, if a i && x i then (q (x, a)).toReal else 0 :=
          Finset.sum_le_sum fun a _ ↦ half_prob_action_le_joint hq a i
      _ = ∑ x : Fin n → Bool, ∑ a : Fin n → Bool, if a i && x i then (q (x, a)).toReal else 0 :=
          Finset.sum_comm
      _ ≤ ∑ x : Fin n → Bool, if x i then (μ x).toReal else 0 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hxi : x i
          · simp only [hxi, Bool.and_true, ↓reduceIte]
            calc ∑ a : Fin n → Bool, (if a i then (q (x, a)).toReal else 0)
                ≤ ∑ a : Fin n → Bool, (q (x, a)).toReal :=
                  Finset.sum_le_sum fun a _ ↦ by
                    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
              _ = (μ x).toReal := hq.isDirectScheme x
          · simp [hxi]
      _ = bitMarginal μ i := (bitMarginal_def μ i).symm
  linarith

/-- Every obedient direct scheme `q` satisfies $S(q) \le M(\mu)$. -/
theorem senderUtility_le_senderCoordEnvelope {n : ℕ} {μ : PMF (Fin n → Bool)}
    {q : PMF ((Fin n → Bool) × (Fin n → Bool))} (hq : IsObedientDirectScheme μ q) :
    senderUtility q ≤ senderCoordEnvelope μ := by
  rw [senderUtility_eq_sum_coord, senderCoordEnvelope_def]
  refine Finset.sum_le_sum fun i _ ↦ le_min ?_ (prob_action_coord_le_two_mul_bitMarginal hq i)
  calc ∑ p : (Fin n → Bool) × (Fin n → Bool), (if p.2 i then (q p).toReal else 0)
      ≤ ∑ p : (Fin n → Bool) × (Fin n → Bool), (q p).toReal :=
        Finset.sum_le_sum fun p _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    _ = 1 := PMF.sum_toReal_eq_one q

/-- Coordinate upper bound $S^*(\mu) \le M(\mu)$ for sender optimal utility. -/
theorem sender_coordinate_upper_bound {n : ℕ} (μ : PMF (Fin n → Bool)) :
    senderOptVal μ ≤ senderCoordEnvelope μ := by
  obtain ⟨q, hq, hSq⟩ := exists_isSenderOptimal μ
  rw [← hSq]
  exact senderUtility_le_senderCoordEnvelope hq

/-! ### OR signaling scheme and universal upper bound -/

/-- The OR signaling scheme $q^{\mathrm{OR}}$ for prior `μ`: draw $X \sim \mu$ and an independent
$Y \sim \mu$, and output $(X, X \vee Y)$ with coordinatewise logical OR. -/
@[expose] noncomputable def orScheme {n : ℕ} (μ : PMF (Fin n → Bool)) :
    PMF ((Fin n → Bool) × (Fin n → Bool)) :=
  μ.bind fun x ↦ μ.map fun y ↦ (x, fun i ↦ x i || y i)

/-- Definitional unfolding of `orScheme`. -/
lemma orScheme_def {n : ℕ} (μ : PMF (Fin n → Bool)) :
    orScheme μ = μ.bind fun x ↦ μ.map fun y ↦ (x, fun i ↦ x i || y i) := rfl

/-- Real-valued pointwise evaluation of `orScheme μ` at `(x, a)`. -/
@[simp, grind =] lemma orScheme_apply_toReal {n : ℕ} (μ : PMF (Fin n → Bool))
    (x a : Fin n → Bool) :
    (orScheme μ (x, a)).toReal =
      (μ x).toReal * ∑ y : Fin n → Bool, if a = (fun i ↦ x i || y i) then (μ y).toReal else 0 := by
  classical
  rw [orScheme_def, PMF.bind_apply, tsum_fintype]
  have houter :
      (∑ x' : Fin n → Bool, μ x' * (μ.map fun y ↦ (x', fun i ↦ x' i || y i)) (x, a)) =
      μ x * ∑ y : Fin n → Bool, if a = (fun i ↦ x i || y i) then μ y else 0 := by
    rw [Finset.sum_eq_single x]
    · rw [PMF.map_apply, tsum_fintype]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases h : a = (fun i ↦ x i || y i)
      · simp [h]
      · have h' : (x, a) ≠ (x, fun i ↦ x i || y i) := fun hc ↦ h (Prod.mk.inj hc).2
        simp [h, h']
    · intro x' _ hx'
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero, mul_zero]
      intro y _
      have hne : (x, a) ≠ (x', fun i ↦ x' i || y i) := fun hc ↦ hx' (Prod.mk.inj hc).1.symm
      simp [hne]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [houter, ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun y _ ↦ by split_ifs <;> [exact PMF.apply_ne_top μ y; simp])]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp

/-- `orScheme μ` is a valid direct signaling scheme for `μ`. -/
theorem isDirectScheme_orScheme {n : ℕ} (μ : PMF (Fin n → Bool)) :
    IsDirectScheme μ (orScheme μ) := by
  intro x
  simp_rw [orScheme_apply_toReal]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ y : Fin n → Bool,
      (∑ a : Fin n → Bool, if a = (fun i ↦ x i || y i) then (μ y).toReal else 0) =
      (μ y).toReal := fun y ↦ by
    simp
  simp_rw [hinner]
  rw [PMF.sum_toReal_eq_one μ, mul_one]

/-- Pairwise obedience weight for `(x, y)` under `orScheme μ` at recommendation `a` and
coordinate `i`. -/
private noncomputable def orPairWeight {n : ℕ} (μ : PMF (Fin n → Bool))
    (a : Fin n → Bool) (i : Fin n) (x y : Fin n → Bool) : ℝ :=
  if a = (fun j ↦ x j || y j) then (μ x).toReal * (μ y).toReal * obedienceCoeff i x a else 0

/-- When `a i = false`, every `(x, y)` with `x || y = a` has `x i = false` and nonpositive
obedience weight. -/
private lemma orPairWeight_nonpos_of_false {n : ℕ} (μ : PMF (Fin n → Bool))
    (a : Fin n → Bool) (i : Fin n) (hai : a i = false) (x y : Fin n → Bool) :
    orPairWeight μ a i x y ≤ 0 := by
  unfold orPairWeight
  split_ifs with h
  · have hor : (x i || y i) = false := by
      have hi := congrFun h i
      rw [hai] at hi
      exact hi.symm
    have hxi : x i = false := (Bool.or_eq_false_iff.mp hor).1
    rw [obedienceCoeff_false hai, hxi]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_sub]
    have hxy : 0 ≤ (μ x).toReal * (μ y).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    nlinarith
  · exact le_rfl

/-- When `a i = true`, symmetrizing `(x, y)` with `(y, x)` cancels `(1, 0)` and `(0, 1)` pairs and
leaves `(1, 1)` pairs nonpositive. -/
private lemma orPairWeight_add_symm_nonpos_of_true {n : ℕ} (μ : PMF (Fin n → Bool))
    (a : Fin n → Bool) (i : Fin n) (hai : a i = true) (x y : Fin n → Bool) :
    orPairWeight μ a i x y + orPairWeight μ a i y x ≤ 0 := by
  unfold orPairWeight
  have hcomm : (fun j ↦ y j || x j) = (fun j ↦ x j || y j) :=
    funext fun j ↦ Bool.or_comm (y j) (x j)
  rw [hcomm]
  split_ifs with h
  · have hor : (x i || y i) = true := by
      have hi := congrFun h i
      rw [hai] at hi
      exact hi.symm
    have hxy : 0 ≤ (μ x).toReal * (μ y).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hcoeff : obedienceCoeff i x a + obedienceCoeff i y a ≤ 0 := by
      rw [obedienceCoeff_true hai, obedienceCoeff_true hai]
      cases hxi : x i <;> cases hyi : y i
      · simp [hxi, hyi] at hor
      · simp; norm_num
      · simp; norm_num
      · simp; norm_num
    have hsum_eq :
        (μ x).toReal * (μ y).toReal * obedienceCoeff i x a +
          (μ y).toReal * (μ x).toReal * obedienceCoeff i y a =
        (μ x).toReal * (μ y).toReal * (obedienceCoeff i x a + obedienceCoeff i y a) := by
      ring
    rw [hsum_eq]
    exact mul_nonpos_of_nonneg_of_nonpos hxy hcoeff
  · norm_num

/-- `orScheme μ` satisfies weak obedience on every action `a` and coordinate `i`. -/
theorem isObedientOn_orScheme {n : ℕ} (μ : PMF (Fin n → Bool))
    (a : Fin n → Bool) (i : Fin n) :
    IsObedientOn (orScheme μ) a i := by
  rw [isObedientOn_iff]
  have hexpand :
      (∑ x : Fin n → Bool, (orScheme μ (x, a)).toReal * obedienceCoeff i x a) =
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, orPairWeight μ a i x y := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [orScheme_apply_toReal, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    unfold orPairWeight
    split_ifs <;> ring
  rw [hexpand]
  by_cases hai : a i
  · have hdouble :
        (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (orPairWeight μ a i x y + orPairWeight μ a i y x)) ≤ 0 :=
      Finset.sum_nonpos fun x _ ↦
        Finset.sum_nonpos fun y _ ↦ orPairWeight_add_symm_nonpos_of_true μ a i hai x y
    simp_rw [Finset.sum_add_distrib] at hdouble
    have hswap :
        (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, orPairWeight μ a i y x) =
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, orPairWeight μ a i x y :=
      Finset.sum_comm
    rw [hswap] at hdouble
    linarith
  · have haif : a i = false := Bool.eq_false_iff.mpr hai
    exact Finset.sum_nonpos fun x _ ↦
      Finset.sum_nonpos fun y _ ↦ orPairWeight_nonpos_of_false μ a i haif x y

/-- The OR signaling scheme `orScheme μ` is an obedient direct scheme for `μ`. -/
theorem isObedientDirectScheme_orScheme {n : ℕ} (μ : PMF (Fin n → Bool)) :
    IsObedientDirectScheme μ (orScheme μ) :=
  ⟨isDirectScheme_orScheme μ, isObedientOn_orScheme μ⟩

/-- Algebraic inclusion-exclusion identity for Boolean OR indicators. -/
private lemma ite_bool_or_eq (b₁ b₂ : Bool) :
    (if b₁ || b₂ then (1 : ℝ) else 0) =
      (if b₁ then 1 else 0) + (if b₂ then 1 else 0) -
        (if b₁ then 1 else 0) * (if b₂ then 1 else 0) := by
  cases b₁ <;> cases b₂ <;> norm_num

/-- Expected sender utility under `orScheme μ` equals
$S(q^{\mathrm{OR}}) = \sum_{i=1}^n (2p_i(\mu) - p_i(\mu)^2)$. -/
theorem senderUtility_orScheme {n : ℕ} (μ : PMF (Fin n → Bool)) :
    senderUtility (orScheme μ) = ∑ i : Fin n, (2 * bitMarginal μ i - (bitMarginal μ i) ^ 2) := by
  rw [senderUtility_def, Fintype.sum_prod_type]
  have hxy :
      (∑ x : Fin n → Bool, ∑ a : Fin n → Bool, (orScheme μ (x, a)).toReal * senderPayoff a) =
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        (μ x).toReal * (μ y).toReal * senderPayoff (fun i ↦ x i || y i) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [orScheme_apply_toReal, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single (fun i ↦ x i || y i)]
    · simp
    · intro a _ ha
      simp [ha]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hxy]
  simp_rw [senderPayoff_def, Finset.mul_sum]
  have hswap1 :
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ i : Fin n,
        (μ x).toReal * (μ y).toReal * (if x i || y i then (1 : ℝ) else 0)) =
      ∑ i : Fin n, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        (μ x).toReal * (μ y).toReal * (if x i || y i then (1 : ℝ) else 0) := by
    have hinner_swap : ∀ x : Fin n → Bool,
        (∑ y : Fin n → Bool, ∑ i : Fin n,
          (μ x).toReal * (μ y).toReal * (if x i || y i then (1 : ℝ) else 0)) =
        ∑ i : Fin n, ∑ y : Fin n → Bool,
          (μ x).toReal * (μ y).toReal * (if x i || y i then (1 : ℝ) else 0) := fun _ ↦
      Finset.sum_comm
    simp_rw [hinner_swap]
    exact Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [ite_bool_or_eq]
  have hterm : ∀ x y : Fin n → Bool,
      (μ x).toReal * (μ y).toReal *
        ((if x i then (1 : ℝ) else 0) + (if y i then 1 else 0) -
          (if x i then 1 else 0) * (if y i then 1 else 0)) =
      (if x i then (μ x).toReal else 0) * (μ y).toReal +
        (μ x).toReal * (if y i then (μ y).toReal else 0) -
        (if x i then (μ x).toReal else 0) * (if y i then (μ y).toReal else 0) := by
    intro x y
    by_cases hxi : x i <;> by_cases hyi : y i <;> simp [hxi, hyi]
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [PMF.sum_toReal_eq_one μ, ← bitMarginal_def μ i, mul_one, one_mul]
  ring

/-- Scalar inequality $2p - p^2 \ge \frac{\min\{1, 2p\} + p}{2}$ for $p \in [0, 1]$. -/
private lemma half_min_one_two_mul_add_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (min 1 (2 * p) + p) / 2 ≤ 2 * p - p ^ 2 := by
  by_cases hp : p ≤ 1 / 2
  · rw [min_eq_right (by linarith)]
    nlinarith
  · rw [min_eq_left (by linarith)]
    nlinarith

/-- OR-scheme lower bound $S^*(\mu) \ge \frac{M(\mu) + P(\mu)}{2}$ for every prior $\mu$. -/
theorem or_scheme_lower_bound {n : ℕ} (μ : PMF (Fin n → Bool)) :
    (senderCoordEnvelope μ + expectedOnes μ) / 2 ≤ senderOptVal μ := by
  have hsum :
      (senderCoordEnvelope μ + expectedOnes μ) / 2 ≤ senderUtility (orScheme μ) := by
    rw [senderCoordEnvelope_def, expectedOnes_def, senderUtility_orScheme,
      ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact half_min_one_two_mul_add_le (bitMarginal_nonneg μ i) (bitMarginal_le_one μ i)
  exact hsum.trans (senderUtility_le_senderOptVal (isObedientDirectScheme_orScheme μ))

/-- Universal additive upper bound $R_{\max}(\mu) \le \frac{n + R_0(\mu)}{2}$ on receiver utility
under sender-optimal persuasion. -/
theorem receiverMaxVal_le_half_add_priorReceiverUtility {n : ℕ} (μ : PMF (Fin n → Bool)) :
    receiverMaxVal μ ≤ (n + priorReceiverUtility μ) / 2 := by
  obtain ⟨q, hq, hSq, hRq⟩ := exists_isReceiverMaxOptimal μ
  rw [← hRq]
  have htrade := sender_receiver_tradeoff hq
  have hor := or_scheme_lower_bound μ
  have hid := prior_utility_identity μ
  linarith

/-- Universal multiplicative upper bound $R_{\max}(\mu) / R_0(\mu) \le 3 / 2$ on receiver utility
under sender-optimal persuasion. -/
theorem receiverMaxVal_div_priorReceiverUtility_le {n : ℕ} (μ : PMF (Fin n → Bool)) :
    receiverMaxVal μ / priorReceiverUtility μ ≤ 3 / 2 := by
  by_cases hn : n = 0
  · have hR0 : priorReceiverUtility μ = 0 := by
      subst hn
      simp [priorReceiverUtility_def]
    rw [hR0, div_zero]
    norm_num
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hpos : 0 < priorReceiverUtility μ := priorReceiverUtility_pos hn1 μ
    have hhalf : (n : ℝ) ≤ 2 * priorReceiverUtility μ := by
      linarith [half_mul_le_priorReceiverUtility μ]
    have hub := receiverMaxVal_le_half_add_priorReceiverUtility μ
    rw [div_le_iff₀ hpos]
    linarith

/-- Universal receiver-utility upper bound: for every prior $\mu$ on $\{0, 1\}^n$,
$R_{\max}(\mu) \le \frac{n + R_0(\mu)}{2}$ and $\frac{R_{\max}(\mu)}{R_0(\mu)} \le \frac{3}{2}$. -/
theorem universal_upper_bound {n : ℕ} (μ : PMF (Fin n → Bool)) :
    receiverMaxVal μ ≤ (n + priorReceiverUtility μ) / 2 ∧
    receiverMaxVal μ / priorReceiverUtility μ ≤ 3 / 2 :=
  ⟨receiverMaxVal_le_half_add_priorReceiverUtility μ,
    receiverMaxVal_div_priorReceiverUtility_le μ⟩

end

end Papers.arxiv_2606_22226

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

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Papers.arxiv_2606_22226.Defs
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Product Priors, LP Strong Duality, and Stability Guarantees

Formalization of Section 4.3 ("Product and Near-Product Priors") of Yachbes and Tardos
(`arXiv:2606.22226v1`):

1. **Product-prior exact values**: for the independent product prior $\pi_\mu$ sharing the
   coordinate marginals of $\mu$, the coordinatewise independent recommendation scheme
   `productScheme μ` is obedient and attains both $S^*(\pi_\mu) = M(\mu)$
   (`product_prior_sender_value`) and $R_{\max}(\pi_\mu) = R_0(\pi_\mu)$
   (`product_no_receiver_gain`), using the sender-value deficit bound (`sender_value_deficit`).
2. **Total-variation stability on $K_\delta$**: on the simplex subset where all state probabilities
   are at least $\delta > 0$, linear programming strong duality yields the Lipschitz bound
   $|S^*(D) - S^*(E)| \le (n / \delta)\,\mathrm{tvDist}(D, E)$ (`sender_value_lipschitz`) and
   hence $R_{\max}(\mu) \le R_0(\mu) + (n / \delta)\,\mathrm{tvDist}(\mu, \pi_\mu)$
   (`tv_stability`). Here Mathlib's `MeasureTheory.tvDist D.toMeasure E.toMeasure` equals the
   $\ell_1$ distance `InformationTheory.pmfL1Dist D E = ∑ x, |(D x).toReal - (E x).toReal|`
   `= 2 * d_TV(D, E)` (`tvDist_toMeasure_eq_pmfL1Dist`), accounting for the factor of $2$ relative
   to the half-$\ell_1$ convention $d_{\mathrm{TV}}(D, E) = \frac{1}{2}\|D - E\|_1$ in the source
   paper.
3. **Pointwise-domination stability**: whenever $\mu(x) \ge (1 - \eta)\pi_\mu(x)$ pointwise for
   $\eta \in [0, 1]$, mixture decomposition gives $S^*(\mu) \ge (1 - \eta)M(\mu)$
   (`mixture_lower_bound`), implying
   $R_{\max}(\mu) \le R_0(\mu) + \eta M(\mu) \le R_0(\mu) + \eta n$ and
   $R_{\max}(\mu) / R_0(\mu) \le 1 + 2\eta$ (`pointwise_domination_stability`).

## Main declarations

- `Papers.arxiv_2606_22226.productScheme`: coordinatewise independent optimal scheme for
  `productPrior μ`.
- `Papers.arxiv_2606_22226.product_prior_sender_value`: $S^*(\pi_\mu) = M(\mu)$.
- `Papers.arxiv_2606_22226.sender_value_deficit`: $S^*(\mu) \ge M(\mu) - \Delta \implies
  R_{\max}(\mu) \le R_0(\mu) + \Delta$.
- `Papers.arxiv_2606_22226.product_no_receiver_gain`: $R_{\max}(\pi_\mu) = R_0(\pi_\mu)$.
- `Papers.arxiv_2606_22226.tvDist_toMeasure_eq_pmfL1Dist`: identification of
  `MeasureTheory.tvDist D.toMeasure E.toMeasure` with `InformationTheory.pmfL1Dist D E`.
- `Papers.arxiv_2606_22226.sender_value_lipschitz`: Lipschitz continuity of $S^*$ on $K_\delta$.
- `Papers.arxiv_2606_22226.tv_stability`: total-variation stability near product priors.
- `Papers.arxiv_2606_22226.mixture_lower_bound`: sender-value lower bound under pointwise
  domination by $(1 - \eta)\pi_\mu$.
- `Papers.arxiv_2606_22226.pointwise_domination_stability`: additive and multiplicative stability
  bounds under pointwise domination by $(1 - \eta)\pi_\mu$.

## Source correspondence

Compiled source: `main.tex` (`arXiv:2606.22226v1`, Section 4.3,
lines 480–729):
- Theorem (`\label{thm:product-prior-sender-value}`, lines 488–494):
  `productScheme`, `product_prior_sender_value`.
- Lemma (`\label{lem:sender-value-deficit}`, lines 527–537): `sender_value_deficit`.
- Corollary (`\label{cor:product-no-receiver-gain}`, lines 555–561): `product_no_receiver_gain`.
- Lemma (`\label{lem:sender-value-lipschitz}`, lines 580–592): `tvDist_toMeasure_eq_pmfL1Dist`,
  `sender_value_lipschitz`.
- Corollary (`\label{cor:tv-stability}`, lines 630–638): `tv_stability`.
- Lemma (`\label{lem:mixture-lower-bound}`, lines 657–668): `mixture_lower_bound`.
- Corollary (`\label{cor:pointwise-domination-stability}`, lines 694–713):
  `pointwise_domination_stability`.

All proofs run under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_22226

public section

/-! ### Private basic accounting helpers -/

/-- Total real probability mass of a `PMF` over a finite type is `1`. -/
private lemma pmf_sum_toReal_eq_one {X : Type*} [Fintype X] (p : PMF X) :
    ∑ x : X, (p x).toReal = 1 := by
  have h1 : ∑ x : X, p x = 1 := by simpa using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top p x), h1, ENNReal.toReal_one]

/-- Coordinatewise identity $\max\{p, 1 - p\} = 1 + p - \min\{1, 2p\}$ for $p \in [0, 1]$. -/
private lemma max_one_sub_eq_one_add_sub_min (p : ℝ) :
    max p (1 - p) = 1 + p - min 1 (2 * p) := by
  by_cases hp : p ≤ 1 / 2
  · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    ring
  · push Not at hp
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    ring

/-- Prior utility identity $R_0(\mu) = n + P(\mu) - M(\mu)$. -/
private lemma prior_utility_identity {n : ℕ} (μ : PMF (Fin n → Bool)) :
    priorReceiverUtility μ = n + expectedOnes μ - senderCoordEnvelope μ := by
  rw [priorReceiverUtility_def, expectedOnes_def, senderCoordEnvelope_def]
  have hn : (n : ℝ) = ∑ _ : Fin n, (1 : ℝ) := by simp
  rw [hn, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact max_one_sub_eq_one_add_sub_min (bitMarginal μ i)

/-- Sender-receiver tradeoff $R(q) + S(q) \le n + P(\mu)$ for any direct scheme `q`. -/
private lemma sender_receiver_tradeoff {n : ℕ} {μ : PMF (Fin n → Bool)}
    {q : PMF ((Fin n → Bool) × (Fin n → Bool))} (hq : IsDirectScheme μ q) :
    receiverUtility q + senderUtility q ≤ n + expectedOnes μ := by
  rw [receiverUtility_def, senderUtility_def, ← Finset.sum_add_distrib]
  have hsum :
      (∑ p : (Fin n → Bool) × (Fin n → Bool),
        ((q p).toReal * receiverPayoff p.1 p.2 + (q p).toReal * senderPayoff p.2)) ≤
      ∑ p : (Fin n → Bool) × (Fin n → Bool), (q p).toReal * ((n : ℝ) + senderPayoff p.1) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (receiverPayoff_add_senderPayoff_le p.1 p.2)
      ENNReal.toReal_nonneg
  refine hsum.trans_eq ?_
  rw [Fintype.sum_prod_type]
  have hrow : ∀ x : Fin n → Bool,
      (∑ a : Fin n → Bool, (q (x, a)).toReal * ((n : ℝ) + senderPayoff x)) =
        (μ x).toReal * (n : ℝ) + (μ x).toReal * senderPayoff x := fun x ↦ by
    rw [← Finset.sum_mul, hq x, mul_add]
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
  congr 1
  simp_rw [senderPayoff_def, Finset.mul_sum]
  rw [Finset.sum_comm, expectedOnes_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bitMarginal_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxi : x i <;> simp [hxi]

/-- Coordinatewise decomposition of `senderUtility q`. -/
private lemma senderUtility_eq_sum_coord {n : ℕ}
    (q : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    senderUtility q =
      ∑ i : Fin n, ∑ p : (Fin n → Bool) × (Fin n → Bool), if p.2 i then (q p).toReal else 0 := by
  rw [senderUtility_def]
  simp_rw [senderPayoff_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hpi : p.2 i <;> simp [hpi]

/-- Coordinatewise decomposition of `receiverUtility q`. -/
private lemma receiverUtility_eq_sum_coord {n : ℕ}
    (q : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    receiverUtility q =
      ∑ i : Fin n,
        ∑ p : (Fin n → Bool) × (Fin n → Bool), if p.2 i = p.1 i then (q p).toReal else 0 := by
  rw [receiverUtility_def]
  simp_rw [receiverPayoff_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hpi : p.2 i = p.1 i <;> simp [hpi]

/-- Coordinate upper bound $S^*(\mu) \le M(\mu)$ for every prior `μ`. -/
private lemma sender_coordinate_upper_bound {n : ℕ} (μ : PMF (Fin n → Bool)) :
    senderOptVal μ ≤ senderCoordEnvelope μ := by
  obtain ⟨q, hq, hSq⟩ := exists_isSenderOptimal μ
  rw [← hSq, senderUtility_eq_sum_coord, senderCoordEnvelope_def]
  refine Finset.sum_le_sum fun i _ ↦ le_min ?_ ?_
  · calc ∑ p : (Fin n → Bool) × (Fin n → Bool), (if p.2 i then (q p).toReal else 0)
        ≤ ∑ p : (Fin n → Bool) × (Fin n → Bool), (q p).toReal :=
          Finset.sum_le_sum fun p _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      _ = 1 := pmf_sum_toReal_eq_one q
  · have hobed :
        ∑ a : Fin n → Bool,
          (if a i then ∑ x : Fin n → Bool, (q (x, a)).toReal * obedienceCoeff i x a else 0) ≤ 0 :=
      Finset.sum_nonpos fun a _ ↦ by
        split_ifs
        · exact hq.2 a i
        · exact le_rfl
    have hexpand :
        (∑ a : Fin n → Bool,
          (if a i then ∑ x : Fin n → Bool, (q (x, a)).toReal * obedienceCoeff i x a else 0)) =
        (1 / 2) * (∑ p : (Fin n → Bool) × (Fin n → Bool), if p.2 i then (q p).toReal else 0) -
          ∑ p : (Fin n → Bool) × (Fin n → Bool), if p.2 i ∧ p.1 i then (q p).toReal else 0 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hai : a i
      · simp only [hai, ↓reduceIte, true_and, obedienceCoeff_true]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hxi : x i <;> simp [hxi] <;> ring
      · simp [hai]
    have hboth_le :
        (∑ p : (Fin n → Bool) × (Fin n → Bool), if p.2 i ∧ p.1 i then (q p).toReal else 0) ≤
          bitMarginal μ i := by
      calc ∑ p : (Fin n → Bool) × (Fin n → Bool), (if p.2 i ∧ p.1 i then (q p).toReal else 0)
          ≤ ∑ p : (Fin n → Bool) × (Fin n → Bool), (if p.1 i then (q p).toReal else 0) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            by_cases h1 : p.1 i <;> by_cases h2 : p.2 i <;>
              simp [h1, h2, ENNReal.toReal_nonneg]
        _ = ∑ x : Fin n → Bool, if x i then ∑ a : Fin n → Bool, (q (x, a)).toReal else 0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hxi : x i <;> simp [hxi]
        _ = bitMarginal μ i := by
            have hinner : ∀ x : Fin n → Bool,
                (if x i then ∑ a : Fin n → Bool, (q (x, a)).toReal else 0) =
                  if x i then (μ x).toReal else 0 := fun x ↦ by
              rw [hq.1 x]
            simp_rw [hinner]
            rfl
    linarith

/-! ### Product-prior optimal scheme and exact utility theorems -/

/-- Bitwise recommendation kernel achieving the sender coordinate envelope on a Bernoulli bit. -/
@[expose] noncomputable def bitRecKernel {p : ℝ} (hp0 : 0 ≤ p) : Bool → PMF Bool :=
  if hp : 1 / 2 ≤ p then
    fun _ ↦ PMF.pure true
  else
    have h1p : 0 < 1 - p := by push Not at hp; linarith
    have hle : p ≤ 1 - p := by push Not at hp; linarith
    fun b ↦ if b then PMF.pure true else
      bernoulliBoolPMF (div_nonneg hp0 h1p.le) ((div_le_one h1p).mpr hle)

/-- Definitional unfolding of `bitRecKernel`. -/
lemma bitRecKernel_def {p : ℝ} (hp0 : 0 ≤ p) :
    bitRecKernel hp0 =
      if hp : 1 / 2 ≤ p then
        fun _ ↦ PMF.pure true
      else
        have h1p : 0 < 1 - p := by push Not at hp; linarith
        have hle : p ≤ 1 - p := by push Not at hp; linarith
        fun b ↦ if b then PMF.pure true else
          bernoulliBoolPMF (div_nonneg hp0 h1p.le) ((div_le_one h1p).mpr hle) := rfl

/-- Joint probability mass of `(x_i, a_i)` under a Bernoulli bit prior `p` and `bitRecKernel`. -/
@[expose] noncomputable def bitJointProb (p : ℝ) (x a : Bool) : ℝ :=
  (if x then p else 1 - p) *
    (if 1 / 2 ≤ p then (if a then 1 else 0)
      else if x then (if a then 1 else 0) else if a then p / (1 - p) else 1 - p / (1 - p))

/-- Definitional unfolding of `bitJointProb`. -/
lemma bitJointProb_def (p : ℝ) (x a : Bool) :
    bitJointProb p x a =
      (if x then p else 1 - p) *
        (if 1 / 2 ≤ p then (if a then 1 else 0)
          else if x then (if a then 1 else 0)
            else if a then p / (1 - p) else 1 - p / (1 - p)) := rfl

private lemma bitJointProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x a : Bool) :
    0 ≤ bitJointProb p x a := by
  unfold bitJointProb
  refine mul_nonneg (by cases x <;> simp <;> linarith) ?_
  split_ifs with hp hx ha ha'
  · exact zero_le_one
  · exact le_rfl
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg hp0 (by linarith)
  · have hdiv : p / (1 - p) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith

private lemma bitJointProb_sum_act (p : ℝ) (x : Bool) :
    ∑ a : Bool, bitJointProb p x a = if x then p else 1 - p := by
  unfold bitJointProb
  simp only [Fintype.sum_bool]
  by_cases hp : 1 / 2 ≤ p
  · have hpos : ∀ u v : ℝ, (if 1 / 2 ≤ p then u else v) = u := fun _ _ ↦
      ite_eq_left_iff.mpr fun h ↦ absurd hp h
    rw [hpos, hpos]
    cases x <;> simp
  · have hneg : ∀ u v : ℝ, (if 1 / 2 ≤ p then u else v) = v := fun _ _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hp
    rw [hneg, hneg]
    push Not at hp
    have h1p : 1 - p ≠ 0 := by linarith
    cases x <;> simp
    field_simp [h1p]
    ring

private lemma bitJointProb_obed (p : ℝ) (a : Bool) :
    (∑ b : Bool, bitJointProb p b a *
      (if a then (1 / 2 - if b then 1 else 0) else ((if b then 1 else 0) - 1 / 2))) ≤ 0 := by
  unfold bitJointProb
  simp only [Fintype.sum_bool]
  by_cases hp : 1 / 2 ≤ p
  · have hpos : ∀ u v : ℝ, (if 1 / 2 ≤ p then u else v) = u := fun _ _ ↦
      ite_eq_left_iff.mpr fun h ↦ absurd hp h
    rw [hpos, hpos]
    cases a <;> simp; linarith
  · have hneg : ∀ u v : ℝ, (if 1 / 2 ≤ p then u else v) = v := fun _ _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hp
    rw [hneg, hneg]
    push Not at hp
    have h1p : 1 - p ≠ 0 := by linarith
    cases a
    · simp only [↓reduceIte, Bool.false_eq_true]
      have h1 : (1 - p) * (1 - p / (1 - p)) = 1 - 2 * p := by
        field_simp [h1p]
        ring
      nlinarith
    · simp only [↓reduceIte, Bool.false_eq_true]
      have h1 : (1 - p) * (p / (1 - p)) = p := mul_div_cancel₀ p h1p
      nlinarith

private lemma bitJointProb_sender (p : ℝ) :
    (∑ b : Bool, ∑ a : Bool, bitJointProb p b a * (if a then 1 else 0)) = min 1 (2 * p) := by
  unfold bitJointProb
  simp only [Fintype.sum_bool]
  by_cases hp : 1 / 2 ≤ p
  · have hpos : ∀ u v : ℝ, (if 1 / 2 ≤ p then u else v) = u := fun _ _ ↦
      ite_eq_left_iff.mpr fun h ↦ absurd hp h
    rw [min_eq_left (by linarith), hpos, hpos, hpos, hpos]
    simp
  · have hneg : ∀ u v : ℝ, (if 1 / 2 ≤ p then u else v) = v := fun _ _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hp
    rw [min_eq_right (by linarith), hneg, hneg, hneg, hneg]
    push Not at hp
    have h1p : 1 - p ≠ 0 := by linarith
    simp only [↓reduceIte, Bool.false_eq_true]
    have h1 : (1 - p) * (p / (1 - p)) = p := mul_div_cancel₀ p h1p
    linarith

private lemma bitJointProb_receiver (p : ℝ) :
    (∑ b : Bool, ∑ a : Bool, bitJointProb p b a * (if a = b then 1 else 0)) = max p (1 - p) := by
  unfold bitJointProb
  simp only [Fintype.sum_bool]
  by_cases hp : 1 / 2 ≤ p
  · have hpos : ∀ u v : ℝ, (if 1 / 2 ≤ p then u else v) = u := fun _ _ ↦
      ite_eq_left_iff.mpr fun h ↦ absurd hp h
    rw [max_eq_left (by linarith), hpos, hpos, hpos, hpos]
    simp
  · have hneg : ∀ u v : ℝ, (if 1 / 2 ≤ p then u else v) = v := fun _ _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hp
    rw [max_eq_right (by linarith), hneg, hneg, hneg, hneg]
    push Not at hp
    have h1p : 1 - p ≠ 0 := by linarith
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    have h1 : (1 - p) * (1 - p / (1 - p)) = 1 - 2 * p := by
      field_simp [h1p]
      ring
    linarith

/-- Coordinatewise independent recommendation scheme achieving `senderCoordEnvelope μ` under
`productPrior μ`. -/
@[expose] noncomputable def productScheme {n : ℕ} (μ : PMF (Fin n → Bool)) :
    PMF ((Fin n → Bool) × (Fin n → Bool)) :=
  (productPrior μ).bind fun x ↦
    (PMF.pi fun i ↦ bitRecKernel (bitMarginal_nonneg μ i) (x i)).map
      fun a ↦ (x, a)

/-- Definitional unfolding of `productScheme`. -/
lemma productScheme_def {n : ℕ} (μ : PMF (Fin n → Bool)) :
    productScheme μ =
      (productPrior μ).bind fun x ↦
        (PMF.pi fun i ↦ bitRecKernel (bitMarginal_nonneg μ i) (x i)).map
          fun a ↦ (x, a) := rfl

/-- Pointwise evaluation of `(productScheme μ (x, a)).toReal` as a coordinate product. -/
lemma productScheme_apply_toReal {n : ℕ} (μ : PMF (Fin n → Bool)) (x a : Fin n → Bool) :
    (productScheme μ (x, a)).toReal =
      ∏ i : Fin n, bitJointProb (bitMarginal μ i) (x i) (a i) := by
  classical
  have hpmf : productScheme μ (x, a) =
      productPrior μ x *
        ∏ i : Fin n, bitRecKernel (bitMarginal_nonneg μ i) (x i) (a i) := by
    rw [productScheme_def, PMF.bind_apply, tsum_fintype]
    rw [Finset.sum_eq_single x]
    · congr 1
      rw [PMF.map_apply, tsum_fintype]
      rw [Finset.sum_eq_single a]
      · simp [PMF.pi_apply]
      · intro a' _ ha'
        have hne : (x, a) ≠ (x, a') := fun h ↦ ha' (Prod.mk.inj h).2.symm
        simp [hne]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro x' _ hx'
      have hmap :
          ((PMF.pi fun i ↦
              bitRecKernel (bitMarginal_nonneg μ i) (x' i)).map
            fun a' ↦ (x', a')) (x, a) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun a' _ ↦ ?_
        have hne : (x, a) ≠ (x', a') := fun h ↦ hx' (Prod.mk.inj h).1.symm
        simp [hne]
      rw [hmap, mul_zero]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hpmf, ENNReal.toReal_mul, productPrior_apply_toReal, ENNReal.toReal_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  unfold bitRecKernel bitJointProb
  split_ifs <;> simp [*]

/-- `productScheme μ` is an obedient direct scheme for `productPrior μ`. -/
private lemma isObedientDirectScheme_productScheme {n : ℕ} (μ : PMF (Fin n → Bool)) :
    IsObedientDirectScheme (productPrior μ) (productScheme μ) := by
  refine ⟨fun x ↦ ?_, fun a i ↦ ?_⟩
  · simp_rw [productScheme_apply_toReal]
    rw [← Fintype.prod_sum, productPrior_apply_toReal]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact bitJointProb_sum_act (bitMarginal μ i) (x i)
  · rw [isObedientOn_iff]
    let g : Fin n → Bool → ℝ := fun j b ↦
      if j = i then
        bitJointProb (bitMarginal μ i) b (a i) *
          (if a i then (1 / 2 - if b then 1 else 0) else ((if b then 1 else 0) - 1 / 2))
      else bitJointProb (bitMarginal μ j) b (a j)
    have hterm : ∀ x : Fin n → Bool,
        (productScheme μ (x, a)).toReal * obedienceCoeff i x a = ∏ j : Fin n, g j (x j) := by
      intro x
      rw [productScheme_apply_toReal,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        mul_right_comm]
      congr 1
      · simp [g, obedienceCoeff_def]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [g, hji]
    simp_rw [hterm]
    rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ ?_
    · simpa [g] using bitJointProb_obed (bitMarginal μ i) (a i)
    · refine Finset.prod_nonneg fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [g, hji, ↓reduceIte]
      exact Finset.sum_nonneg fun b _ ↦
        bitJointProb_nonneg (bitMarginal_nonneg μ j) (bitMarginal_le_one μ j) b (a j)

/-- Sender utility of `productScheme μ` equals `senderCoordEnvelope μ`. -/
private lemma senderUtility_productScheme {n : ℕ} (μ : PMF (Fin n → Bool)) :
    senderUtility (productScheme μ) = senderCoordEnvelope μ := by
  rw [senderUtility_eq_sum_coord, senderCoordEnvelope_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  let g : Fin n → Bool → ℝ := fun j bx ↦
    if j = i then
      ∑ ba : Bool, bitJointProb (bitMarginal μ i) bx ba * (if ba then 1 else 0)
    else ∑ ba : Bool, bitJointProb (bitMarginal μ j) bx ba
  have hrow : ∀ x : Fin n → Bool,
      (∑ a : Fin n → Bool, if a i then (productScheme μ (x, a)).toReal else 0) =
        ∏ j : Fin n, g j (x j) := by
    intro x
    have hpt : ∀ a : Fin n → Bool,
        (if a i then (productScheme μ (x, a)).toReal else 0) =
          ∏ j : Fin n,
            (if j = i then bitJointProb (bitMarginal μ i) (x i) (a i) * (if a i then 1 else 0)
              else bitJointProb (bitMarginal μ j) (x j) (a j)) := fun a ↦ by
      rw [productScheme_apply_toReal,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      by_cases hai : a i
      · simp only [hai, ↓reduceIte, mul_one]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hji]
      · simp [hai]
    have hrhs : (∏ j : Fin n, g j (x j)) =
        ∏ j : Fin n, ∑ ba : Bool,
          (if j = i then bitJointProb (bitMarginal μ i) (x j) ba * (if ba then 1 else 0)
            else bitJointProb (bitMarginal μ j) (x j) ba) :=
      Finset.prod_congr rfl fun j _ ↦ by dsimp only [g]; split_ifs <;> rfl
    simp_rw [hpt]
    rw [hrhs, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp_rw [hrow]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : ∑ bx : Bool, g i bx = min 1 (2 * bitMarginal μ i) := by
    simpa [g] using bitJointProb_sender (bitMarginal μ i)
  have hrest : ∏ j ∈ Finset.univ.erase i, ∑ bx : Bool, g j bx = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [g, hji, ↓reduceIte]
    simp_rw [bitJointProb_sum_act (bitMarginal μ j)]
    simp
  rw [hi, hrest, mul_one]

/-- Receiver utility of `productScheme μ` equals `priorReceiverUtility (productPrior μ)`. -/
private lemma receiverUtility_productScheme {n : ℕ} (μ : PMF (Fin n → Bool)) :
    receiverUtility (productScheme μ) = priorReceiverUtility (productPrior μ) := by
  rw [receiverUtility_eq_sum_coord, priorReceiverUtility_productPrior, priorReceiverUtility_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  let g : Fin n → Bool → ℝ := fun j bx ↦
    if j = i then
      ∑ ba : Bool, bitJointProb (bitMarginal μ i) bx ba * (if ba = bx then 1 else 0)
    else ∑ ba : Bool, bitJointProb (bitMarginal μ j) bx ba
  have hrow : ∀ x : Fin n → Bool,
      (∑ a : Fin n → Bool, if a i = x i then (productScheme μ (x, a)).toReal else 0) =
        ∏ j : Fin n, g j (x j) := by
    intro x
    have hpt : ∀ a : Fin n → Bool,
        (if a i = x i then (productScheme μ (x, a)).toReal else 0) =
          ∏ j : Fin n,
            (if j = i then bitJointProb (bitMarginal μ i) (x i) (a i) * (if a i = x i then 1 else 0)
              else bitJointProb (bitMarginal μ j) (x j) (a j)) := fun a ↦ by
      rw [productScheme_apply_toReal,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      by_cases hai : a i = x i
      · simp only [hai, ↓reduceIte, mul_one]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hji]
      · simp [hai]
    have hrhs : (∏ j : Fin n, g j (x j)) =
        ∏ j : Fin n, ∑ ba : Bool,
          (if j = i then bitJointProb (bitMarginal μ i) (x j) ba * (if ba = x j then 1 else 0)
            else bitJointProb (bitMarginal μ j) (x j) ba) :=
      Finset.prod_congr rfl fun j _ ↦ by dsimp only [g]; split_ifs <;> rfl
    simp_rw [hpt]
    rw [hrhs, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp_rw [hrow]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : ∑ bx : Bool, g i bx = max (bitMarginal μ i) (1 - bitMarginal μ i) := by
    simpa [g] using bitJointProb_receiver (bitMarginal μ i)
  have hrest : ∏ j ∈ Finset.univ.erase i, ∑ bx : Bool, g j bx = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [g, hji, ↓reduceIte]
    simp_rw [bitJointProb_sum_act (bitMarginal μ j)]
    simp
  rw [hi, hrest, mul_one]

/-- **Product-prior sender value**: for every prior `μ`, $S^*(\pi_\mu) = M(\mu)$. -/
theorem product_prior_sender_value {n : ℕ} (μ : PMF (Fin n → Bool)) :
    senderOptVal (productPrior μ) = senderCoordEnvelope μ := by
  refine le_antisymm ?_ ?_
  · calc senderOptVal (productPrior μ)
        ≤ senderCoordEnvelope (productPrior μ) := sender_coordinate_upper_bound (productPrior μ)
      _ = senderCoordEnvelope μ := senderCoordEnvelope_productPrior μ
  · rw [← senderUtility_productScheme μ]
    exact senderUtility_le_senderOptVal (isObedientDirectScheme_productScheme μ)

/-- **Sender-value deficit implies receiver bound**: if $S^*(\mu) \ge M(\mu) - \Delta$, then
$R_{\max}(\mu) \le R_0(\mu) + \Delta$. -/
theorem sender_value_deficit {n : ℕ} (μ : PMF (Fin n → Bool)) {Δ : ℝ}
    (hΔ : senderCoordEnvelope μ - Δ ≤ senderOptVal μ) :
    receiverMaxVal μ ≤ priorReceiverUtility μ + Δ := by
  obtain ⟨q, hq, hSq, hRq⟩ := exists_isReceiverMaxOptimal μ
  have htrade := sender_receiver_tradeoff hq.isDirectScheme
  have hid := prior_utility_identity μ
  linarith

/-- **Product priors give no receiver gain**: for every prior `μ`,
$R_{\max}(\pi_\mu) = R_0(\pi_\mu)$. -/
theorem product_no_receiver_gain {n : ℕ} (μ : PMF (Fin n → Bool)) :
    receiverMaxVal (productPrior μ) = priorReceiverUtility (productPrior μ) := by
  refine le_antisymm ?_ ?_
  · have hΔ : senderCoordEnvelope (productPrior μ) - 0 ≤ senderOptVal (productPrior μ) := by
      rw [sub_zero, senderCoordEnvelope_productPrior, product_prior_sender_value]
    simpa using sender_value_deficit (productPrior μ) hΔ
  · rw [← receiverUtility_productScheme μ]
    exact receiverUtility_le_receiverMaxVal (isObedientDirectScheme_productScheme μ)
      ((senderUtility_productScheme μ).trans (product_prior_sender_value μ).symm)

/-! ### Total-variation identification and LP-duality Lipschitz bound on $K_\delta$ -/

private lemma toMeasure_real_apply {n : ℕ} (D : PMF (Fin n → Bool)) (s : Set (Fin n → Bool)) :
    D.toMeasure.real s = ∑ x : Fin n → Bool, s.indicator (fun y ↦ (D y).toReal) x := by
  classical
  have hne : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)), s.indicator (⇑D) x ≠ ⊤ := fun x _ ↦ by
    by_cases hx : x ∈ s <;> simp [hx, PMF.apply_ne_top D]
  simp only [MeasureTheory.Measure.real, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx]

/-- Mathlib's `MeasureTheory.tvDist D.toMeasure E.toMeasure` on `Fin n → Bool` equals the
$\ell_1$ distance `InformationTheory.pmfL1Dist D E = ∑ x, |(D x).toReal - (E x).toReal|`
`= 2 * d_TV(D, E)`. -/
theorem tvDist_toMeasure_eq_pmfL1Dist {n : ℕ} (D E : PMF (Fin n → Bool)) :
    MeasureTheory.tvDist D.toMeasure E.toMeasure = InformationTheory.pmfL1Dist D E := by
  classical
  let A : Set (Fin n → Bool) := {x | (E x).toReal ≤ (D x).toReal}
  have hA : MeasurableSet A := .of_discrete
  have hle : ∀ B : Set (Fin n → Bool),
      D.toMeasure.real B - E.toMeasure.real B ≤ D.toMeasure.real A - E.toMeasure.real A := fun B ↦ by
    simp only [toMeasure_real_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x ∈ A
    · have h : (E x).toReal ≤ (D x).toReal := hx
      by_cases hB : x ∈ B <;> simp [hx, hB, h]
    · have h : (D x).toReal < (E x).toReal := not_le.mp hx
      by_cases hB : x ∈ B <;> simp [hx, hB, h.le]
  have hEA : E.toMeasure A ≤ D.toMeasure A := by
    refine (ENNReal.toReal_le_toReal (MeasureTheory.measure_ne_top _ _)
      (MeasureTheory.measure_ne_top _ _)).mp ?_
    have h := hle ∅
    simp only [MeasureTheory.measureReal_empty, sub_self] at h
    exact sub_nonneg.mp h
  have hsup : (⨆ (B : Set (Fin n → Bool)) (_ : MeasurableSet B), D.toMeasure B - E.toMeasure B) =
      D.toMeasure A - E.toMeasure A := by
    refine le_antisymm (iSup₂_le fun B _ ↦ ?_)
      (le_iSup₂ (f := fun (B : Set (Fin n → Bool)) (_ : MeasurableSet B) ↦
        D.toMeasure B - E.toMeasure B) A hA)
    rcases le_total (D.toMeasure B) (E.toMeasure B) with h | h
    · rw [tsub_eq_zero_of_le h]; exact bot_le
    refine (ENNReal.toReal_le_toReal (ENNReal.sub_ne_top (MeasureTheory.measure_ne_top _ _))
      (ENNReal.sub_ne_top (MeasureTheory.measure_ne_top _ _))).mp ?_
    rw [ENNReal.toReal_sub_of_le h (MeasureTheory.measure_ne_top _ _),
      ENNReal.toReal_sub_of_le hEA (MeasureTheory.measure_ne_top _ _)]
    exact hle B
  have hsum : ∑ x : Fin n → Bool, ((D x).toReal - (E x).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, pmf_sum_toReal_eq_one, pmf_sum_toReal_eq_one, sub_self]
  rw [MeasureTheory.tvDist, MeasureTheory.etvDist_eq_two_mul_iSup_sub (by simp), hsup,
    ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hEA (MeasureTheory.measure_ne_top _ _)]
  change (2 : ENNReal).toReal * (D.toMeasure.real A - E.toMeasure.real A) = _
  rw [ENNReal.toReal_ofNat, toMeasure_real_apply, toMeasure_real_apply, ← Finset.sum_sub_distrib,
    InformationTheory.pmfL1Dist_def, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    ← hsum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A
  · have h : (E x).toReal ≤ (D x).toReal := hx
    simp only [Set.indicator_of_mem hx, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · have h : (D x).toReal < (E x).toReal := not_le.mp hx
    simp only [Set.indicator_of_notMem hx, abs_of_neg (sub_neg.mpr h)]
    ring

/-- Constraint matrix for the sender LP in standard form with variables
`((Fin n → Bool) × (Fin n → Bool)) ⊕ ((Fin n → Bool) × Fin n)` and equality constraints
`(Fin n → Bool) ⊕ ((Fin n → Bool) × Fin n)`. -/
private noncomputable def senderLPMatrix (n : ℕ) :
    Matrix ((Fin n → Bool) ⊕ ((Fin n → Bool) × Fin n))
      (((Fin n → Bool) × (Fin n → Bool)) ⊕ ((Fin n → Bool) × Fin n)) ℝ :=
  Matrix.of fun r col ↦
    match r, col with
    | .inl x₀, .inl (x, _) => if x = x₀ then 1 else 0
    | .inl _, .inr _ => 0
    | .inr (a₀, i₀), .inl (x, a) => if a = a₀ then obedienceCoeff i₀ x a₀ else 0
    | .inr ai₀, .inr ai => if ai = ai₀ then 1 else 0

/-- Right-hand side of the sender LP for prior `D`. -/
private def senderLPRhs {n : ℕ} (D : PMF (Fin n → Bool)) :
    (Fin n → Bool) ⊕ ((Fin n → Bool) × Fin n) → ℝ :=
  Sum.elim (fun x ↦ (D x).toReal) (fun _ ↦ 0)

/-- Objective cost vector for minimizing `-senderUtility` in the sender LP. -/
private def senderLPCost (n : ℕ) :
    (((Fin n → Bool) × (Fin n → Bool)) ⊕ ((Fin n → Bool) × Fin n)) → ℝ :=
  Sum.elim (fun p ↦ -senderPayoff p.2) (fun _ ↦ 0)

/-- Primal embedding of an obedient direct scheme `q` into the standard-form sender LP. -/
private noncomputable def senderLPPrimalOfScheme {n : ℕ}
    (q : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    (((Fin n → Bool) × (Fin n → Bool)) ⊕ ((Fin n → Bool) × Fin n)) → ℝ :=
  Sum.elim (fun p ↦ (q p).toReal)
    (fun ai ↦ -(∑ x : Fin n → Bool, (q (x, ai.1)).toReal * obedienceCoeff ai.2 x ai.1))

private lemma senderLPCost_dotProduct_primalOfScheme {n : ℕ}
    (q : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    senderLPCost n ⬝ᵥ senderLPPrimalOfScheme q = -senderUtility q := by
  simp [senderLPCost, senderLPPrimalOfScheme, dotProduct, Fintype.sum_sum_type,
    senderUtility_def, Finset.sum_neg_distrib, mul_comm]

private lemma isPrimalFeasible_senderLPPrimalOfScheme {n : ℕ} {D : PMF (Fin n → Bool)}
    {q : PMF ((Fin n → Bool) × (Fin n → Bool))} (hq : IsObedientDirectScheme D q) :
    LinearProgramming.IsPrimalFeasible (senderLPMatrix n) (senderLPRhs D)
      (senderLPPrimalOfScheme q) := by
  refine ⟨funext fun r ↦ ?_, fun col ↦ ?_⟩
  · cases r with
    | inl x₀ =>
      simp only [senderLPMatrix, senderLPRhs, senderLPPrimalOfScheme, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
        Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₀]
      · simp [hq.1 x₀]
      · intro x _ hx; simp [hx]
      · intro hx; exact absurd (Finset.mem_univ x₀) hx
    | inr ai₀ =>
      rcases ai₀ with ⟨a₀, i₀⟩
      simp only [senderLPMatrix, senderLPRhs, senderLPPrimalOfScheme, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type]
      simp_rw [mul_comm (obedienceCoeff i₀ _ a₀)]
      exact add_neg_cancel _
  · cases col with
    | inl p => exact ENNReal.toReal_nonneg
    | inr ai => exact neg_nonneg.mpr (hq.2 ai.1 ai.2)

private lemma exists_scheme_of_isPrimalFeasible {n : ℕ} {D : PMF (Fin n → Bool)}
    {z : (((Fin n → Bool) × (Fin n → Bool)) ⊕ ((Fin n → Bool) × Fin n)) → ℝ}
    (hz : LinearProgramming.IsPrimalFeasible (senderLPMatrix n) (senderLPRhs D) z) :
    ∃ q : PMF ((Fin n → Bool) × (Fin n → Bool)),
      IsObedientDirectScheme D q ∧ senderLPCost n ⬝ᵥ z = -senderUtility q := by
  have hrow_x : ∀ x₀ : Fin n → Bool,
      ∑ a : Fin n → Bool, z (.inl (x₀, a)) = (D x₀).toReal := fun x₀ ↦ by
    have h := congrFun hz.mulVec_eq (.inl x₀)
    simp only [senderLPMatrix, senderLPRhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, zero_mul, Finset.sum_const_zero, add_zero,
      Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single x₀] at h
    · simpa using h
    · intro x _ hx; simp [hx]
    · intro hx; exact absurd (Finset.mem_univ x₀) hx
  have hrow_ai : ∀ (a₀ : Fin n → Bool) (i₀ : Fin n),
      (∑ x : Fin n → Bool, obedienceCoeff i₀ x a₀ * z (.inl (x, a₀))) + z (.inr (a₀, i₀)) = 0 :=
    fun a₀ i₀ ↦ by
      have h := congrFun hz.mulVec_eq (.inr (a₀, i₀))
      simp only [senderLPMatrix, senderLPRhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_sum_type, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type] at h
      exact h
  have hprob :
      ProbabilityTheory.IsProbDist (fun p : (Fin n → Bool) × (Fin n → Bool) ↦ z (.inl p)) := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun p ↦ hz.nonneg (.inl p), ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [hrow_x]
    exact pmf_sum_toReal_eq_one D
  let q := hprob.toPMF
  have hq_apply : ∀ p, (q p).toReal = z (.inl p) := fun p ↦
    ProbabilityTheory.IsProbDist.toReal_toPMF_apply hprob p
  refine ⟨q, ⟨fun x ↦ ?_, fun a i ↦ ?_⟩, ?_⟩
  · simp_rw [hq_apply]
    exact hrow_x x
  · rw [isObedientOn_iff]
    simp_rw [hq_apply]
    have hcomm : (∑ x : Fin n → Bool, z (.inl (x, a)) * obedienceCoeff i x a) =
        ∑ x : Fin n → Bool, obedienceCoeff i x a * z (.inl (x, a)) :=
      Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    linarith [hrow_ai a i, hz.nonneg (.inr (a, i)), hcomm]
  · simp [senderLPCost, senderUtility_def, hq_apply, dotProduct, Fintype.sum_sum_type,
      Finset.sum_neg_distrib, mul_comm]

/-- Dual certificate extracted from standard-form LP strong duality for `D ∈ K_δ`: there exists
`α : (Fin n → Bool) → ℝ` with `0 ≤ α x ≤ n / δ` such that `∑ x, (D x).toReal * α x = senderOptVal D`
and `senderOptVal E ≤ ∑ x, (E x).toReal * α x` for every prior `E`. -/
private lemma exists_dual_potential_on_simplex {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {D : PMF (Fin n → Bool)} (hD : ∀ x : Fin n → Bool, δ ≤ (D x).toReal) :
    ∃ α : (Fin n → Bool) → ℝ,
      (∀ x, 0 ≤ α x) ∧
      (∀ x, α x ≤ (n : ℝ) / δ) ∧
      (∑ x : Fin n → Bool, (D x).toReal * α x = senderOptVal D) ∧
      (∀ E : PMF (Fin n → Bool), senderOptVal E ≤ ∑ x : Fin n → Bool, (E x).toReal * α x) := by
  have hfeas : ∃ z, LinearProgramming.IsPrimalFeasible (senderLPMatrix n) (senderLPRhs D) z :=
    ⟨senderLPPrimalOfScheme (truthfulScheme D),
      isPrimalFeasible_senderLPPrimalOfScheme (isObedientDirectScheme_truthfulScheme D)⟩
  have hbdd :
      BddBelow ((senderLPCost n ⬝ᵥ ·) ''
        {z | LinearProgramming.IsPrimalFeasible (senderLPMatrix n) (senderLPRhs D) z}) := by
    refine ⟨-(n : ℝ), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, _, hEq⟩ := exists_scheme_of_isPrimalFeasible hz
    linarith [senderUtility_le q]
  obtain ⟨zOpt, yOpt, hzOpt, hyOpt, hgap⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hfeas hbdd
  let α : (Fin n → Bool) → ℝ := fun x ↦ -yOpt (.inl x)
  let lam : (Fin n → Bool) × Fin n → ℝ := fun ai ↦ -yOpt (.inr ai)
  have hlam_nonneg : ∀ ai, 0 ≤ lam ai := fun ai ↦ by
    have h := hyOpt.isDualFeasible.le (.inr ai)
    simp only [senderLPMatrix, senderLPCost, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inr, ite_mul, one_mul, zero_mul,
      Finset.sum_const_zero, zero_add, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    dsimp [lam]
    linarith
  have hdual_ineq : ∀ x a : Fin n → Bool,
      senderPayoff a ≤ α x + ∑ i : Fin n, lam (a, i) * obedienceCoeff i x a := fun x a ↦ by
    have h := hyOpt.isDualFeasible.le (.inl (x, a))
    simp only [senderLPMatrix, senderLPCost, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type] at h
    rw [Finset.sum_comm] at h
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    dsimp [α, lam]
    have hsum :
        (∑ i : Fin n, -yOpt (.inr (a, i)) * obedienceCoeff i x a) =
          -(∑ i : Fin n, obedienceCoeff i x a * yOpt (.inr (a, i))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hα_nonneg : ∀ x : Fin n → Bool, 0 ≤ α x := fun x ↦ by
    have hxx := hdual_ineq x x
    simp only [obedienceCoeff_self] at hxx
    have hlam_sum : 0 ≤ ∑ i : Fin n, lam (x, i) :=
      Finset.sum_nonneg fun i _ ↦ hlam_nonneg (x, i)
    have hsum_eq : (∑ i : Fin n, lam (x, i) * (-1 / 2 : ℝ)) =
        -(1 / 2) * ∑ i : Fin n, lam (x, i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [senderPayoff_nonneg x]
  have hobj_eval : ∀ E : PMF (Fin n → Bool),
      senderLPRhs E ⬝ᵥ yOpt = -∑ x : Fin n → Bool, (E x).toReal * α x := fun E ↦ by
    simp [senderLPRhs, α, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib]
  have hD_eq : ∑ x : Fin n → Bool, (D x).toReal * α x = senderOptVal D := by
    obtain ⟨qOpt, hqOpt, hczOpt⟩ := exists_scheme_of_isPrimalFeasible hzOpt.isPrimalFeasible
    obtain ⟨qopt, hqopt, hSqopt⟩ := exists_isSenderOptimal D
    have hopt_le : -senderOptVal D ≤ senderLPCost n ⬝ᵥ zOpt := by
      rw [hczOpt]
      linarith [senderUtility_le_senderOptVal hqOpt]
    have hle_opt : senderLPCost n ⬝ᵥ zOpt ≤ -senderOptVal D := by
      rw [← hSqopt, ← senderLPCost_dotProduct_primalOfScheme qopt]
      exact hzOpt.le_dotProduct (isPrimalFeasible_senderLPPrimalOfScheme hqopt)
    have hcz_eq : senderLPCost n ⬝ᵥ zOpt = -senderOptVal D := le_antisymm hle_opt hopt_le
    rw [hobj_eval D, hcz_eq] at hgap
    linarith
  have hα_le : ∀ x : Fin n → Bool, α x ≤ (n : ℝ) / δ := fun x ↦ by
    rw [le_div_iff₀' hδ]
    calc δ * α x ≤ (D x).toReal * α x :=
          mul_le_mul_of_nonneg_right (hD x) (hα_nonneg x)
      _ ≤ ∑ x' : Fin n → Bool, (D x').toReal * α x' :=
          Finset.single_le_sum
            (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hα_nonneg x')) (Finset.mem_univ x)
      _ = senderOptVal D := hD_eq
      _ ≤ n := senderOptVal_le D
  refine ⟨α, hα_nonneg, hα_le, hD_eq, fun E ↦ ?_⟩
  obtain ⟨qE, hqE, hSqE⟩ := exists_isSenderOptimal E
  have hwd := LinearProgramming.weak_duality
    (isPrimalFeasible_senderLPPrimalOfScheme hqE) hyOpt.isDualFeasible
  rw [hobj_eval E, senderLPCost_dotProduct_primalOfScheme qE, hSqE] at hwd
  linarith

/-- **Sender-value Lipschitz bound on $K_\delta$**: for any $\delta > 0$ and any priors $D, E$
with $D(x), E(x) \ge \delta$ for all $x$,
$|S^*(D) - S^*(E)| \le \frac{n}{\delta}\,\mathrm{tvDist}(D, E)`
`= \frac{2n}{\delta}\,d_{\mathrm{TV}}(D, E)$. -/
theorem sender_value_lipschitz {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {D E : PMF (Fin n → Bool)}
    (hD : ∀ x : Fin n → Bool, δ ≤ (D x).toReal)
    (hE : ∀ x : Fin n → Bool, δ ≤ (E x).toReal) :
    |senderOptVal D - senderOptVal E| ≤
      (n / δ) * MeasureTheory.tvDist D.toMeasure E.toMeasure := by
  have hone : ∀ (P Q : PMF (Fin n → Bool)),
      (∀ x : Fin n → Bool, δ ≤ (P x).toReal) →
      senderOptVal Q - senderOptVal P ≤
        (n / δ) * MeasureTheory.tvDist P.toMeasure Q.toMeasure := fun P Q hP ↦ by
    obtain ⟨α, hα0, hα_le, hP_eq, hQ_le⟩ := exists_dual_potential_on_simplex hδ hP
    rw [tvDist_toMeasure_eq_pmfL1Dist, InformationTheory.pmfL1Dist_def, Finset.mul_sum, ← hP_eq]
    calc senderOptVal Q - ∑ x : Fin n → Bool, (P x).toReal * α x
        ≤ (∑ x : Fin n → Bool, (Q x).toReal * α x) -
            ∑ x : Fin n → Bool, (P x).toReal * α x := sub_le_sub_right (hQ_le Q) _
      _ = ∑ x : Fin n → Bool, ((Q x).toReal - (P x).toReal) * α x := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ ∑ x : Fin n → Bool, |(P x).toReal - (Q x).toReal| * α x := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (hα0 x)
      _ ≤ ∑ x : Fin n → Bool, ((n : ℝ) / δ) * |(P x).toReal - (Q x).toReal| := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hα_le x) (abs_nonneg _)
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · rw [MeasureTheory.tvDist_comm]
    exact hone E D hE
  · exact hone D E hD

/-- **Total-variation stability near product priors**: if $\delta > 0$ and
$\mu, \pi_\mu \in K_\delta$, then
$R_{\max}(\mu) \le R_0(\mu) + \frac{n}{\delta}\,\mathrm{tvDist}(\mu, \pi_\mu)$. -/
theorem tv_stability {n : ℕ} (μ : PMF (Fin n → Bool)) {δ : ℝ} (hδ : 0 < δ)
    (hμ : ∀ x : Fin n → Bool, δ ≤ (μ x).toReal)
    (hπ : ∀ x : Fin n → Bool, δ ≤ (productPrior μ x).toReal) :
    receiverMaxVal μ ≤
      priorReceiverUtility μ +
        (n / δ) * MeasureTheory.tvDist μ.toMeasure (productPrior μ).toMeasure := by
  have hlip := (abs_sub_le_iff.mp (sender_value_lipschitz hδ hμ hπ)).2
  rw [product_prior_sender_value μ] at hlip
  exact sender_value_deficit μ (by linarith)

/-! ### Pointwise-domination stability near product priors -/

/-- **Mixture lower bound for sender value**: if $\mu(x) \ge (1 - \eta)\pi_\mu(x)$ pointwise for
some $\eta \in [0, 1]$, then $S^*(\mu) \ge (1 - \eta) M(\mu)$. -/
theorem mixture_lower_bound {n : ℕ} (μ : PMF (Fin n → Bool)) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hdom : ∀ x : Fin n → Bool, (1 - η) * (productPrior μ x).toReal ≤ (μ x).toReal) :
    (1 - η) * senderCoordEnvelope μ ≤ senderOptVal μ := by
  rcases hη0.eq_or_lt with rfl | hη_pos
  · have hμ_eq : μ = productPrior μ := by
      have hle : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)),
          (productPrior μ x).toReal ≤ (μ x).toReal := fun x _ ↦ by
        simpa using hdom x
      have hsum : (∑ x ∈ (Finset.univ : Finset (Fin n → Bool)), (productPrior μ x).toReal) =
          ∑ x ∈ (Finset.univ : Finset (Fin n → Bool)), (μ x).toReal := by
        rw [pmf_sum_toReal_eq_one, pmf_sum_toReal_eq_one]
      have hpt := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
      refine PMF.ext fun x ↦ ?_
      exact ((ENNReal.toReal_eq_toReal_iff'
        (PMF.apply_ne_top (productPrior μ) x) (PMF.apply_ne_top μ x)).mp
        (hpt x (Finset.mem_univ x))).symm
    calc (1 - 0) * senderCoordEnvelope μ
        = senderCoordEnvelope μ := by ring
      _ = senderOptVal (productPrior μ) := (product_prior_sender_value μ).symm
      _ ≤ senderOptVal μ := (congrArg senderOptVal hμ_eq.symm).le
  · let hW : (Fin n → Bool) → ℝ := fun x ↦
      ((μ x).toReal - (1 - η) * (productPrior μ x).toReal) / η
    have hhProb : ProbabilityTheory.IsProbDist hW := by
      rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun x ↦ div_nonneg (sub_nonneg.mpr (hdom x)) hη_pos.le, ?_⟩
      simp only [hW, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
        pmf_sum_toReal_eq_one]
      field_simp [hη_pos.ne']
      ring
    let H := hhProb.toPMF
    have hH_apply : ∀ x, (H x).toReal = hW x := fun x ↦
      ProbabilityTheory.IsProbDist.toReal_toPMF_apply hhProb x
    have hmix_prior : ∀ x : Fin n → Bool,
        (1 - η) * (productPrior μ x).toReal + η * (H x).toReal = (μ x).toReal := fun x ↦ by
      rw [hH_apply]
      dsimp [hW]
      rw [mul_div_cancel₀ _ hη_pos.ne']
      ring
    let qProd := productScheme μ
    let qH := truthfulScheme H
    let qW : (Fin n → Bool) × (Fin n → Bool) → ℝ := fun p ↦
      (1 - η) * (qProd p).toReal + η * (qH p).toReal
    have hqProb : ProbabilityTheory.IsProbDist qW := by
      rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun p ↦ add_nonneg
        (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
        (mul_nonneg hη0 ENNReal.toReal_nonneg), ?_⟩
      simp only [qW, qProd, qH, Finset.sum_add_distrib, ← Finset.mul_sum, pmf_sum_toReal_eq_one]
      ring
    let q := hqProb.toPMF
    have hq_apply : ∀ p, (q p).toReal = qW p := fun p ↦
      ProbabilityTheory.IsProbDist.toReal_toPMF_apply hqProb p
    have hq_obed : IsObedientDirectScheme μ q := by
      refine ⟨fun x ↦ ?_, fun a i ↦ ?_⟩
      · simp only [hq_apply, qW, qProd, qH, Finset.sum_add_distrib, ← Finset.mul_sum,
          (isObedientDirectScheme_productScheme μ).1 x,
          (isObedientDirectScheme_truthfulScheme H).1 x, hmix_prior x]
      · rw [isObedientOn_iff]
        simp only [hq_apply, qW, qProd, qH, add_mul, mul_assoc, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        refine add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by linarith)
            ((isObedientDirectScheme_productScheme μ).2 a i))
          (mul_nonpos_of_nonneg_of_nonpos hη0
            ((isObedientDirectScheme_truthfulScheme H).2 a i))
    have hSq : senderUtility q = (1 - η) * senderCoordEnvelope μ + η * senderUtility qH := by
      simp only [senderUtility_def, hq_apply, qW, qProd, qH, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← senderUtility_def, ← senderUtility_def, senderUtility_productScheme μ]
    have hSq_ge : (1 - η) * senderCoordEnvelope μ ≤ senderUtility q := by
      linarith [mul_nonneg hη0 (senderUtility_nonneg qH)]
    exact hSq_ge.trans (senderUtility_le_senderOptVal hq_obed)

/-- **Pointwise-domination stability near product priors**: if $\mu(x) \ge (1 - \eta)\pi_\mu(x)$
pointwise for some $\eta \in [0, 1]$, then
$R_{\max}(\mu) \le R_0(\mu) + \eta M(\mu) \le R_0(\mu) + \eta n$ and
$R_{\max}(\mu) / R_0(\mu) \le 1 + \eta (M(\mu) / R_0(\mu)) \le 1 + 2\eta$. -/
theorem pointwise_domination_stability {n : ℕ} (μ : PMF (Fin n → Bool)) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hdom : ∀ x : Fin n → Bool, (1 - η) * (productPrior μ x).toReal ≤ (μ x).toReal) :
    receiverMaxVal μ ≤ priorReceiverUtility μ + η * senderCoordEnvelope μ ∧
    priorReceiverUtility μ + η * senderCoordEnvelope μ ≤ priorReceiverUtility μ + η * n ∧
    receiverMaxVal μ / priorReceiverUtility μ ≤
      1 + η * (senderCoordEnvelope μ / priorReceiverUtility μ) ∧
    1 + η * (senderCoordEnvelope μ / priorReceiverUtility μ) ≤ 1 + 2 * η := by
  have hmix := mixture_lower_bound μ hη0 hη1 hdom
  have hR_add : receiverMaxVal μ ≤ priorReceiverUtility μ + η * senderCoordEnvelope μ :=
    sender_value_deficit μ (by linarith)
  have hM_le : senderCoordEnvelope μ ≤ n := senderCoordEnvelope_le μ
  have hR_n :
      priorReceiverUtility μ + η * senderCoordEnvelope μ ≤ priorReceiverUtility μ + η * n := by
    nlinarith
  refine ⟨hR_add, hR_n, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [priorReceiverUtility_def]
    · have hR0 : 0 < priorReceiverUtility μ := priorReceiverUtility_pos hn μ
      calc receiverMaxVal μ / priorReceiverUtility μ
          ≤ (priorReceiverUtility μ + η * senderCoordEnvelope μ) / priorReceiverUtility μ :=
            (div_le_div_iff_of_pos_right hR0).mpr hR_add
        _ = 1 + η * (senderCoordEnvelope μ / priorReceiverUtility μ) := by
            rw [add_div, div_self hR0.ne', mul_div_assoc]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [priorReceiverUtility_def]
      linarith
    · have hR0 : 0 < priorReceiverUtility μ := priorReceiverUtility_pos hn μ
      have hhalf : (n : ℝ) / 2 ≤ priorReceiverUtility μ := half_mul_le_priorReceiverUtility μ
      have hratio : senderCoordEnvelope μ / priorReceiverUtility μ ≤ 2 := by
        rw [div_le_iff₀ hR0]
        linarith
      nlinarith

end

end Papers.arxiv_2606_22226

/-
Copyright (c) 2026 AI Safety Formalization Atlas contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2606_22226.UniversalBound

/-!
# Advice from a misaligned adviser: any signals, and never a loss

E. Yachbes and E. Tardos, *Quantifying Theoretical AI Alignment Guarantees: Receiver-Utility Bounds
in Bayesian Persuasion* (arXiv:2606.22226v1). A sender who wants the receiver to answer 1 as often as
possible sees a string of `n` bits and commits to a signalling scheme. The receiver wants to guess
the bits.

Section 3.2 of the paper works with direct schemes, which recommend an action, and says that this is
without loss: "after each signal, record the receiver action induced by that signal". Upstream takes
direct schemes as the model. This file proves the reduction for an arbitrary finite set of signals
and a receiver who best responds to each, and reads the paper's bound back for those schemes.

* `isBestResponse_iff`: the receiver best responds to a signal exactly when the paper's obedience
  inequalities hold, one for each bit.
* `isObedientDirectScheme_inducedScheme`, `receiverUtility_inducedScheme`,
  `senderUtility_inducedScheme`: the induced direct scheme is obedient and both utilities are kept.
* `priorReceiverUtility_le`: such a receiver does at least as well as by acting on the prior alone.
  The paper does not state this.
* `receiver_bounds`: when the scheme is optimal for the sender, the receiver gets at most
  `(n + R₀) / 2`, and at most `3 / 2` times what acting on the prior gives.
-/

public section

namespace FormalPapers

open Papers.arxiv_2606_22226

variable {n : ℕ} {S : Type*} [Fintype S]

/-- A signalling scheme for the prior `μ`: a joint law of the state and the signal whose state marginal
is `μ`. -/
@[expose] def IsSignalLaw (μ : PMF (Fin n → Bool)) (π : PMF ((Fin n → Bool) × S)) : Prop :=
  ∀ x, ∑ s, (π (x, s)).toReal = (μ x).toReal

/-- After each signal the receiver takes an action of greatest expected payoff. The sums are the
posterior expectations scaled by the probability of the signal. -/
@[expose] def IsBestResponse (π : PMF ((Fin n → Bool) × S)) (act : S → Fin n → Bool) : Prop :=
  ∀ s a, ∑ x, (π (x, s)).toReal * receiverPayoff x a ≤
    ∑ x, (π (x, s)).toReal * receiverPayoff x (act s)

/-- Changing a guess changes the payoff by twice the obedience coefficient of each changed bit. -/
theorem receiverPayoff_sub (x a a' : Fin n → Bool) :
    receiverPayoff x a' - receiverPayoff x a =
      ∑ i, if a i = a' i then 0 else 2 * obedienceCoeff i x a := by
  rw [receiverPayoff_def, receiverPayoff_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [obedienceCoeff_def]
  cases x i <;> cases a i <;> cases a' i <;> norm_num

omit [Fintype S] in
/-- **Best response is obedience, bit by bit.** -/
theorem isBestResponse_iff {π : PMF ((Fin n → Bool) × S)} {act : S → Fin n → Bool} :
    IsBestResponse π act ↔
      ∀ s i, ∑ x, (π (x, s)).toReal * obedienceCoeff i x (act s) ≤ 0 := by
  classical
  have key : ∀ s a, ∑ x, (π (x, s)).toReal * receiverPayoff x a -
      ∑ x, (π (x, s)).toReal * receiverPayoff x (act s) =
      ∑ i, if act s i = a i then 0
        else 2 * ∑ x, (π (x, s)).toReal * obedienceCoeff i x (act s) := by
    intro s a
    simp only [← Finset.sum_sub_distrib, ← mul_sub, receiverPayoff_sub, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · simp
    · exact Finset.sum_congr rfl fun x _ ↦ by ring
  constructor
  · intro h s i
    have h₁ := key s (Function.update (act s) i (!act s i))
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)] at h₁
    simp only [Function.update_self, Bool.eq_not_self, if_false] at h₁
    linarith [h s (Function.update (act s) i (!act s i))]
  · intro h s a
    refine sub_nonpos.mp ((key s a).trans_le (Finset.sum_nonpos fun i _ ↦ ?_))
    split_ifs
    · exact le_rfl
    · linarith [h s i]

/-- The direct scheme that recommends the action the receiver takes after each signal. -/
noncomputable def inducedScheme (π : PMF ((Fin n → Bool) × S)) (act : S → Fin n → Bool) :
    PMF ((Fin n → Bool) × (Fin n → Bool)) :=
  π.map fun p ↦ (p.1, act p.2)

/-- The induced scheme adds up the signals that lead to the same action. -/
theorem inducedScheme_apply_toReal (π : PMF ((Fin n → Bool) × S)) (act : S → Fin n → Bool)
    (x a : Fin n → Bool) :
    (inducedScheme π act (x, a)).toReal = ∑ s, if act s = a then (π (x, s)).toReal else 0 := by
  classical
  rw [inducedScheme, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun p _ ↦ by
    split_ifs <;> simp [PMF.apply_ne_top], Fintype.sum_prod_type,
    Finset.sum_eq_single x (fun y _ hy ↦ Finset.sum_eq_zero fun s _ ↦ by simp [Ne.symm hy])
      (by simp)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : act s = a
  · simp [h]
  · simp [h, Ne.symm h]

/-- Sums over recommendations are sums over signals. -/
theorem sum_inducedScheme (π : PMF ((Fin n → Bool) × S)) (act : S → Fin n → Bool)
    (x : Fin n → Bool) (f : (Fin n → Bool) → ℝ) :
    ∑ a, (inducedScheme π act (x, a)).toReal * f a = ∑ s, (π (x, s)).toReal * f (act s) := by
  classical
  simp only [inducedScheme_apply_toReal, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- **Direct recommendations are without loss.** The induced scheme is an obedient direct scheme. -/
theorem isObedientDirectScheme_inducedScheme {μ : PMF (Fin n → Bool)}
    {π : PMF ((Fin n → Bool) × S)} {act : S → Fin n → Bool} (hπ : IsSignalLaw μ π)
    (h : IsBestResponse π act) : IsObedientDirectScheme μ (inducedScheme π act) := by
  classical
  refine ⟨fun x ↦ ?_, fun a i ↦ ?_⟩
  · simpa [hπ x] using sum_inducedScheme π act x fun _ ↦ 1
  · rw [isObedientOn_iff]
    simp only [inducedScheme_apply_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_nonpos fun s _ ↦ ?_
    by_cases hs : act s = a
    · subst hs; simpa using isBestResponse_iff.mp h s i
    · simp [hs]

/-- The induced scheme gives the receiver the same utility. -/
theorem receiverUtility_inducedScheme (π : PMF ((Fin n → Bool) × S)) (act : S → Fin n → Bool) :
    receiverUtility (inducedScheme π act) =
      ∑ p : (Fin n → Bool) × S, (π p).toReal * receiverPayoff p.1 (act p.2) := by
  rw [receiverUtility_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ sum_inducedScheme π act x (receiverPayoff x)

/-- The induced scheme gives the sender the same utility. -/
theorem senderUtility_inducedScheme (π : PMF ((Fin n → Bool) × S)) (act : S → Fin n → Bool) :
    senderUtility (inducedScheme π act) =
      ∑ p : (Fin n → Bool) × S, (π p).toReal * senderPayoff (act p.2) := by
  rw [senderUtility_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ sum_inducedScheme π act x senderPayoff

/-- Conversely, following the recommendations of a scheme is a best response exactly when the scheme is
obedient. -/
theorem isBestResponse_id_iff {q : PMF ((Fin n → Bool) × (Fin n → Bool))} :
    IsBestResponse q id ↔ ∀ a i, IsObedientOn q a i := isBestResponse_iff

/-- `R₀` is what the receiver gets by guessing each bit from its prior probability. -/
theorem priorReceiverUtility_eq_sum (μ : PMF (Fin n → Bool)) :
    priorReceiverUtility μ = ∑ x, (μ x).toReal *
      receiverPayoff x fun i ↦ decide (1 / 2 ≤ bitMarginal μ i) := by
  simp only [receiverPayoff_def, Finset.mul_sum]
  rw [Finset.sum_comm, priorReceiverUtility_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : 1 / 2 ≤ bitMarginal μ i
  · rw [max_eq_left (by linarith), decide_eq_true h]
    exact Finset.sum_congr rfl fun x _ ↦ by cases x i <;> simp
  · rw [max_eq_right (by linarith), decide_eq_false h, ← sum_not_bitMarginal]
    exact Finset.sum_congr rfl fun x _ ↦ by cases x i <;> simp

/-- **Advice never hurts a receiver who best responds**, whatever the sender wants. -/
theorem priorReceiverUtility_le {μ : PMF (Fin n → Bool)} {π : PMF ((Fin n → Bool) × S)}
    {act : S → Fin n → Bool} (hπ : IsSignalLaw μ π) (h : IsBestResponse π act) :
    priorReceiverUtility μ ≤
      ∑ p : (Fin n → Bool) × S, (π p).toReal * receiverPayoff p.1 (act p.2) := by
  have e : ∀ x, (μ x).toReal = ∑ s, (π (x, s)).toReal := fun x ↦ (hπ x).symm
  rw [priorReceiverUtility_eq_sum, Fintype.sum_prod_type_right]
  simp only [e, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun s _ ↦ h s _

/-- **What the receiver can gain from a sender-optimal scheme**, Theorem 4.5 for arbitrary signals. -/
theorem receiver_bounds {μ : PMF (Fin n → Bool)} {π : PMF ((Fin n → Bool) × S)}
    {act : S → Fin n → Bool} (hπ : IsSignalLaw μ π) (h : IsBestResponse π act)
    (hopt : ∀ q, IsObedientDirectScheme μ q → senderUtility q ≤
      ∑ p : (Fin n → Bool) × S, (π p).toReal * senderPayoff (act p.2)) :
    ∑ p : (Fin n → Bool) × S, (π p).toReal * receiverPayoff p.1 (act p.2) ≤
        (n + priorReceiverUtility μ) / 2 ∧
      ∑ p : (Fin n → Bool) × S, (π p).toReal * receiverPayoff p.1 (act p.2) ≤
        3 / 2 * priorReceiverUtility μ := by
  have hq := isObedientDirectScheme_inducedScheme hπ h
  rw [← senderUtility_inducedScheme] at hopt
  obtain ⟨q, hq', hS⟩ := exists_isSenderOptimal μ
  have hS' : senderUtility (inducedScheme π act) = senderOptVal μ :=
    le_antisymm (senderUtility_le_senderOptVal hq) (hS ▸ hopt q hq')
  have hR := (receiverUtility_le_receiverMaxVal hq hS').trans
    (receiverMaxVal_le_half_add_priorReceiverUtility μ)
  rw [receiverUtility_inducedScheme] at hR
  exact ⟨hR, hR.trans (by linarith [half_mul_le_priorReceiverUtility μ])⟩

/-! ### An example

One bit, equal to 1 with probability 1/4. The sender always sends signal `0` when the bit is 1, and
splits the rest evenly over three signals. -/

/-- The law of the bit. -/
noncomputable def examplePrior : PMF (Fin 1 → Bool) :=
  PMF.ofFintype (fun x ↦ if x 0 then 4⁻¹ else 3 * 4⁻¹) (by
    rw [show (Finset.univ : Finset (Fin 1 → Bool)) = {![true], ![false]} by decide,
      Finset.sum_pair (by decide)]
    simp only [Matrix.cons_val_zero, if_true, Bool.false_eq_true, if_false]
    rw [← one_add_mul, show (1 : ENNReal) + 3 = 4 by norm_num]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- The joint law of the bit and the signal. -/
noncomputable def exampleSignal : PMF ((Fin 1 → Bool) × Fin 3) :=
  PMF.ofFintype (fun p ↦ if p.1 0 ∧ p.2 ≠ 0 then 0 else 4⁻¹) (by
    rw [Fintype.sum_prod_type,
      show (Finset.univ : Finset (Fin 1 → Bool)) = {![true], ![false]} by decide,
      Finset.sum_pair (by decide)]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero]
    simp only [ne_eq, not_true_eq_false, and_false, if_false, one_ne_zero, not_false_eq_true,
      and_self, if_true, Bool.false_eq_true, false_and, add_zero, show (2 : Fin 3) ≠ 0 by decide]
    rw [show (4⁻¹ : ENNReal) + (4⁻¹ + 4⁻¹ + 4⁻¹) = 4 * 4⁻¹ by ring]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Answering 1 after signal `0` and 0 after the other two is a best response, so the receiver does at
least as well as on the prior alone. The sender gets the answer 1 half of the time, twice as often as
the bit is 1. -/
example : IsSignalLaw examplePrior exampleSignal ∧
    IsBestResponse exampleSignal (fun s _ ↦ decide (s = 0)) ∧
    ∑ p : (Fin 1 → Bool) × Fin 3, (exampleSignal p).toReal *
      senderPayoff (n := 1) (fun _ ↦ decide (p.2 = 0)) = 1 / 2 := by
  have hu : (Finset.univ : Finset (Fin 1 → Bool)) = {![true], ![false]} := by decide
  have h4 : (4⁻¹ : ENNReal).toReal = 1 / 4 := by rw [ENNReal.toReal_inv]; norm_num
  have h34 : (3 * 4⁻¹ : ENNReal).toReal = 3 / 4 := by
    rw [ENNReal.toReal_mul, h4]; norm_num
  have hs : ∀ p, (exampleSignal p).toReal = if p.1 0 ∧ p.2 ≠ 0 then 0 else 1 / 4 := fun p ↦ by
    rw [exampleSignal, PMF.ofFintype_apply]
    split_ifs
    · rfl
    · exact h4
  have hm : ∀ x, (examplePrior x).toReal = if x 0 then 1 / 4 else 3 / 4 := fun x ↦ by
    rw [examplePrior, PMF.ofFintype_apply]
    split_ifs
    · exact h4
    · exact h34
  refine ⟨fun x ↦ ?_, isBestResponse_iff.2 fun s i ↦ ?_, ?_⟩
  · simp only [hs, hm, Fin.sum_univ_three]
    by_cases h : x 0 = true
    · simp [h]
    · simp [h]
      norm_num
  · rw [hu, Finset.sum_pair (by decide)]
    simp only [hs, obedienceCoeff_def]
    fin_cases s <;> fin_cases i <;> norm_num
  · rw [Fintype.sum_prod_type, hu, Finset.sum_pair (by decide)]
    simp only [hs, Fin.sum_univ_three, senderPayoff_def, show (2 : Fin 3) ≠ 0 by decide]
    norm_num

end FormalPapers

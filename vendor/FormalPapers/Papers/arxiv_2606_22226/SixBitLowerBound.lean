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
# Six-Bit Lower Bound on the Alignment Ratio

Formalization of the six-bit lower bound construction of Yachbes and Tardos
(`arXiv:2606.22226v1`, Section 6, "A Six-Bit Lower Bound", lines 731–924). Under standard Lean
axioms, we construct the six-bit prior $\mu^{\mathrm{lb}}$ on $\{0,1\}^6$, the primal obedient
direct scheme $q$, and the dual certificate $(y, \lambda)$ proving $S^*(\mu^{\mathrm{lb}}) = 5$,
$R_0(\mu^{\mathrm{lb}}) = 31/10$, $R_{\max}(\mu^{\mathrm{lb}}) = 39/10$, and
$R_{\max}(\mu^{\mathrm{lb}}) / R_0(\mu^{\mathrm{lb}}) = 39/31 > 5/4$.

## Main declarations

- `Papers.arxiv_2606_22226.sixBitPrior`: the six-bit prior $\mu^{\mathrm{lb}}$ supported on six
  states in $\{0,1\}^6$.
- `Papers.arxiv_2606_22226.sixBitPrimalScheme`: the explicit primal obedient direct scheme $q$
  for `sixBitPrior` supported on eight state-action pairs.
- `Papers.arxiv_2606_22226.six_bit_primal`: verification that `sixBitPrimalScheme` is an
  obedient direct scheme for `sixBitPrior` with sender utility `5` and receiver utility `39 / 10`.
- `Papers.arxiv_2606_22226.six_bit_dual`: dual linear-programming certificate proving
  `senderOptVal sixBitPrior ≤ 5`.
- `Papers.arxiv_2606_22226.six_bit_lower_bound`: exact values
  `priorReceiverUtility sixBitPrior = 31 / 10`, `senderOptVal sixBitPrior = 5`,
  `receiverMaxVal sixBitPrior = 39 / 10`, and ratio `39 / 31 > 5 / 4`.

## Source correspondence

Compiled source: `main.tex` (`arXiv:2606.22226v1`):
- Definition of $\mu^{\mathrm{lb}}$ (lines 733–744): `sixBitPrior`.
- Lemma `lem:six-bit-primal` (lines 746–801): `sixBitPrimalScheme`,
  `isObedientDirectScheme_sixBitPrimalScheme`, `senderUtility_sixBitPrimalScheme`,
  `receiverUtility_sixBitPrimalScheme`, `six_bit_primal`.
- Lemma `lem:six-bit-dual` (lines 803–867): `six_bit_dual`.
- Theorem `thm:six-bit-lower-bound` (lines 869–924): `bitMarginal_sixBitPrior`,
  `expectedOnes_sixBitPrior`, `priorReceiverUtility_sixBitPrior`, `senderOptVal_sixBitPrior`,
  `receiverMaxVal_sixBitPrior`, `six_bit_lower_bound`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_22226

public section

/-! ### Octal encoding and integer table helpers -/

/-- Upper three bits `b₀b₁b₂` of a 6-bit string as an octal digit in `Fin 8`. -/
private def toHi (x : Fin 6 → Bool) : Fin 8 :=
  ⟨(if x 0 then 4 else 0) + (if x 1 then 2 else 0) + (if x 2 then 1 else 0), by
    split_ifs <;> omega⟩

/-- Lower three bits `b₃b₄b₅` of a 6-bit string as an octal digit in `Fin 8`. -/
private def toLo (x : Fin 6 → Bool) : Fin 8 :=
  ⟨(if x 3 then 4 else 0) + (if x 4 then 2 else 0) + (if x 5 then 1 else 0), by
    split_ifs <;> omega⟩

/-- Octal pair encoding `(hi, lo) : Fin 8 × Fin 8` of a 6-bit string. -/
private def toOct (x : Fin 6 → Bool) : Fin 8 × Fin 8 :=
  (toHi x, toLo x)

/-- Decoding an octal pair `(hi, lo) : Fin 8 × Fin 8` back to `Fin 6 → Bool`. -/
private def ofOct (p : Fin 8 × Fin 8) : Fin 6 → Bool :=
  ![p.1.1.testBit 2, p.1.1.testBit 1, p.1.1.testBit 0,
    p.2.1.testBit 2, p.2.1.testBit 1, p.2.1.testBit 0]

private lemma toOct_ofOct (p : Fin 8 × Fin 8) : toOct (ofOct p) = p := by
  decide +revert

private lemma ofOct_toOct (x : Fin 6 → Bool) : ofOct (toOct x) = x := by
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i; fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = b0, x 1 = b1, x 2 = b2, x 3 = b3, x 4 = b4, x 5 = b5
  decide +revert

private lemma sum_fin6Bool_eq_sum_oct {α : Type*} [AddCommMonoid α] (g : Fin 8 → Fin 8 → α) :
    ∑ x : Fin 6 → Bool, g (toHi x) (toLo x) = ∑ hi : Fin 8, ∑ lo : Fin 8, g hi lo := by
  have hbij :
      ∑ x : Fin 6 → Bool, g (toHi x) (toLo x) = ∑ p : Fin 8 × Fin 8, g p.1 p.2 :=
    Fintype.sum_bijective toOct
      ⟨fun x y h ↦ by rw [← ofOct_toOct x, h, ofOct_toOct],
       fun p ↦ ⟨ofOct p, toOct_ofOct p⟩⟩
      (fun x ↦ g (toHi x) (toLo x)) (fun p ↦ g p.1 p.2) (fun _ ↦ rfl)
  rw [hbij, Fintype.sum_prod_type]

/-- Bit `i : Fin 6` extracted from an octal pair `(hi, lo) : Fin 8 × Fin 8`. -/
private def octBit (hi lo : Fin 8) (i : Fin 6) : Bool :=
  match i.1 with
  | 0 => hi.1.testBit 2
  | 1 => hi.1.testBit 1
  | 2 => hi.1.testBit 0
  | 3 => lo.1.testBit 2
  | 4 => lo.1.testBit 1
  | _ => lo.1.testBit 0

private lemma octBit_toOct (x : Fin 6 → Bool) (i : Fin 6) :
    octBit (toHi x) (toLo x) i = x i := by
  have h := congr_fun (ofOct_toOct x) i
  fin_cases i <;> exact h

/-- Integer receiver payoff $u_R(x, a) \in \{0,\dots,6\}$ on octal pairs. -/
private def receiverPayoffOctInt (hx lx ha la : Fin 8) : ℤ :=
  ∑ i : Fin 6, if octBit ha la i = octBit hx lx i then 1 else 0

/-- Integer sender payoff $u_S(a) \in \{0,\dots,6\}$ on an octal pair. -/
private def senderPayoffOctInt (ha la : Fin 8) : ℤ :=
  ∑ i : Fin 6, if octBit ha la i then 1 else 0

/-- Scaled integer obedience coefficient $2 C_i(x, a) \in \{-1, 1\}$ on octal pairs. -/
private def obedienceCoeffOctInt2 (i : Fin 6) (hx lx ha la : Fin 8) : ℤ :=
  if octBit ha la i then (1 - 2 * if octBit hx lx i then 1 else 0)
  else ((2 * if octBit hx lx i then 1 else 0) - 1)

private lemma receiverPayoff_eq_cast (x a : Fin 6 → Bool) :
    receiverPayoff x a =
      ((receiverPayoffOctInt (toHi x) (toLo x) (toHi a) (toLo a) : ℤ) : ℝ) := by
  rw [receiverPayoff_def, receiverPayoffOctInt, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [octBit_toOct x i, octBit_toOct a i]
  split_ifs <;> simp

private lemma senderPayoff_eq_cast (a : Fin 6 → Bool) :
    senderPayoff a = ((senderPayoffOctInt (toHi a) (toLo a) : ℤ) : ℝ) := by
  rw [senderPayoff_def, senderPayoffOctInt, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [octBit_toOct a i]
  split_ifs <;> simp

private lemma obedienceCoeff_eq_cast (i : Fin 6) (x a : Fin 6 → Bool) :
    obedienceCoeff i x a =
      ((obedienceCoeffOctInt2 i (toHi x) (toLo x) (toHi a) (toLo a) : ℤ) : ℝ) / 2 := by
  rw [obedienceCoeff_def, obedienceCoeffOctInt2, octBit_toOct x i, octBit_toOct a i]
  cases ha : a i <;> cases hx : x i <;> simp <;> norm_num

/-! ### Six-bit prior $\mu^{\mathrm{lb}}$ and primal scheme $q$ -/

/-- Scaled integer weights $10 \cdot \mu^{\mathrm{lb}}(x)$ indexed by octal pairs `(hi, lo)`:
- `001 000` = `(1, 0)` $\mapsto 2$
- `010 111` = `(2, 7)` $\mapsto 3$
- `100 011` = `(4, 3)` $\mapsto 1$
- `100 101` = `(4, 5)` $\mapsto 1$
- `100 110` = `(4, 6)` $\mapsto 1$
- `111 000` = `(7, 0)` $\mapsto 2$. -/
private def priorOctInt10 (hi lo : Fin 8) : ℤ :=
  match hi.1, lo.1 with
  | 1, 0 => 2
  | 2, 7 => 3
  | 4, 3 => 1
  | 4, 5 => 1
  | 4, 6 => 1
  | 7, 0 => 2
  | _, _ => 0

private lemma priorOctInt10_nonneg (hi lo : Fin 8) : 0 ≤ priorOctInt10 hi lo := by
  decide +revert

private lemma sum_priorOctInt10 :
    ∑ hi : Fin 8, ∑ lo : Fin 8, priorOctInt10 hi lo = 10 := by
  decide

private lemma isProbDist_sixBitPrior :
    ProbabilityTheory.IsProbDist
      (fun x : Fin 6 → Bool ↦ ((priorOctInt10 (toHi x) (toLo x) : ℤ) : ℝ) / 10) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun x ↦
    div_nonneg (Int.cast_nonneg (priorOctInt10_nonneg _ _)) (by norm_num), ?_⟩
  rw [sum_fin6Bool_eq_sum_oct (fun hi lo ↦ ((priorOctInt10 hi lo : ℤ) : ℝ) / 10)]
  simp only [← Finset.sum_div, ← Int.cast_sum, sum_priorOctInt10]
  norm_num

/-- The six-bit prior $\mu^{\mathrm{lb}}$ on $\{0,1\}^6$ (`main.tex`, lines 733–744):
$\mu^{\mathrm{lb}}(010111) = 3/10$, $\mu^{\mathrm{lb}}(100110) = \mu^{\mathrm{lb}}(100011) =
\mu^{\mathrm{lb}}(100101) = 1/10$, and
$\mu^{\mathrm{lb}}(001000) = \mu^{\mathrm{lb}}(111000) = 1/5$. -/
noncomputable def sixBitPrior : PMF (Fin 6 → Bool) :=
  isProbDist_sixBitPrior.toPMF

/-- Pointwise real probability mass of `sixBitPrior`. -/
private lemma sixBitPrior_apply_toReal (x : Fin 6 → Bool) :
    (sixBitPrior x).toReal = ((priorOctInt10 (toHi x) (toLo x) : ℤ) : ℝ) / 10 :=
  ProbabilityTheory.IsProbDist.toReal_toPMF_apply _ x

/-- Evaluation of `sixBitPrior` on its six support states. -/
theorem sixBitPrior_support_values :
    (sixBitPrior ![false, true, false, true, true, true]).toReal = 3 / 10 ∧
    (sixBitPrior ![true, false, false, true, true, false]).toReal = 1 / 10 ∧
    (sixBitPrior ![true, false, false, false, true, true]).toReal = 1 / 10 ∧
    (sixBitPrior ![false, false, true, false, false, false]).toReal = 1 / 5 ∧
    (sixBitPrior ![true, true, true, false, false, false]).toReal = 1 / 5 ∧
    (sixBitPrior ![true, false, false, true, false, true]).toReal = 1 / 10 := by
  simp only [sixBitPrior_apply_toReal,
    show priorOctInt10 (toHi ![false, true, false, true, true, true])
      (toLo ![false, true, false, true, true, true]) = 3 from by decide,
    show priorOctInt10 (toHi ![true, false, false, true, true, false])
      (toLo ![true, false, false, true, true, false]) = 1 from by decide,
    show priorOctInt10 (toHi ![true, false, false, false, true, true])
      (toLo ![true, false, false, false, true, true]) = 1 from by decide,
    show priorOctInt10 (toHi ![false, false, true, false, false, false])
      (toLo ![false, false, true, false, false, false]) = 2 from by decide,
    show priorOctInt10 (toHi ![true, true, true, false, false, false])
      (toLo ![true, true, true, false, false, false]) = 2 from by decide,
    show priorOctInt10 (toHi ![true, false, false, true, false, true])
      (toLo ![true, false, false, true, false, true]) = 1 from by decide]
  norm_num

/-- Scaled integer joint weights $10 \cdot q(x, a)$ indexed by octal pairs:
- `(100 101, 100 111)` = `((4, 5), (4, 7))` $\mapsto 1$,
  `(100 110, 100 111)` = `((4, 6), (4, 7))` $\mapsto 1$
- `(001 000, 011 111)` = `((1, 0), (3, 7))` $\mapsto 2$,
  `(010 111, 011 111)` = `((2, 7), (3, 7))` $\mapsto 2$
- `(100 011, 111 011)` = `((4, 3), (7, 3))` $\mapsto 1$,
  `(111 000, 111 011)` = `((7, 0), (7, 3))` $\mapsto 1$
- `(010 111, 111 111)` = `((2, 7), (7, 7))` $\mapsto 1$,
  `(111 000, 111 111)` = `((7, 0), (7, 7))` $\mapsto 1$. -/
private def primalOctInt10 (hx lx ha la : Fin 8) : ℤ :=
  match hx.1, lx.1, ha.1, la.1 with
  | 4, 5, 4, 7 => 1
  | 4, 6, 4, 7 => 1
  | 1, 0, 3, 7 => 2
  | 2, 7, 3, 7 => 2
  | 4, 3, 7, 3 => 1
  | 7, 0, 7, 3 => 1
  | 2, 7, 7, 7 => 1
  | 7, 0, 7, 7 => 1
  | _, _, _, _ => 0

private lemma primalOctInt10_nonneg (hx lx ha la : Fin 8) :
    0 ≤ primalOctInt10 hx lx ha la := by
  decide +revert

private lemma sum_primalOctInt10 :
    ∑ hx : Fin 8, ∑ lx : Fin 8, ∑ ha : Fin 8, ∑ la : Fin 8,
      primalOctInt10 hx lx ha la = 10 := by
  decide

private lemma isProbDist_sixBitPrimalScheme :
    ProbabilityTheory.IsProbDist
      (fun p : (Fin 6 → Bool) × (Fin 6 → Bool) ↦
        ((primalOctInt10 (toHi p.1) (toLo p.1) (toHi p.2) (toLo p.2) : ℤ) : ℝ) / 10) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun p ↦
    div_nonneg (Int.cast_nonneg (primalOctInt10_nonneg _ _ _ _)) (by norm_num), ?_⟩
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : Fin 6 → Bool,
      (∑ a : Fin 6 → Bool,
        ((primalOctInt10 (toHi x) (toLo x) (toHi a) (toLo a) : ℤ) : ℝ) / 10) =
      ∑ ha : Fin 8, ∑ la : Fin 8,
        ((primalOctInt10 (toHi x) (toLo x) ha la : ℤ) : ℝ) / 10 :=
    fun x ↦ sum_fin6Bool_eq_sum_oct
      (fun ha la ↦ ((primalOctInt10 (toHi x) (toLo x) ha la : ℤ) : ℝ) / 10)
  simp_rw [hinner]
  rw [sum_fin6Bool_eq_sum_oct
    (fun hx lx ↦ ∑ ha : Fin 8, ∑ la : Fin 8, ((primalOctInt10 hx lx ha la : ℤ) : ℝ) / 10)]
  simp only [← Finset.sum_div, ← Int.cast_sum, sum_primalOctInt10]
  norm_num

/-- The six-bit primal obedient direct scheme $q$ (`main.tex`, lines 758–766). -/
noncomputable def sixBitPrimalScheme : PMF ((Fin 6 → Bool) × (Fin 6 → Bool)) :=
  isProbDist_sixBitPrimalScheme.toPMF

/-- Pointwise real probability mass of `sixBitPrimalScheme`. -/
private lemma sixBitPrimalScheme_apply_toReal (x a : Fin 6 → Bool) :
    (sixBitPrimalScheme (x, a)).toReal =
      ((primalOctInt10 (toHi x) (toLo x) (toHi a) (toLo a) : ℤ) : ℝ) / 10 :=
  ProbabilityTheory.IsProbDist.toReal_toPMF_apply _ (x, a)

/-! ### Lemma `lem:six-bit-primal`: Primal scheme feasibility and utilities -/

private lemma primalOctInt10_marginal (hx lx : Fin 8) :
    ∑ ha : Fin 8, ∑ la : Fin 8, primalOctInt10 hx lx ha la = priorOctInt10 hx lx := by
  decide +revert

private lemma primalOctInt10_obedient (ha la : Fin 8) (i : Fin 6) :
    ∑ hx : Fin 8, ∑ lx : Fin 8,
      primalOctInt10 hx lx ha la * obedienceCoeffOctInt2 i hx lx ha la ≤ 0 := by
  decide +revert

private lemma primalOctInt10_senderUtility :
    ∑ hx : Fin 8, ∑ lx : Fin 8, ∑ ha : Fin 8, ∑ la : Fin 8,
      primalOctInt10 hx lx ha la * senderPayoffOctInt ha la = 50 := by
  decide

private lemma primalOctInt10_receiverUtility :
    ∑ hx : Fin 8, ∑ lx : Fin 8, ∑ ha : Fin 8, ∑ la : Fin 8,
      primalOctInt10 hx lx ha la * receiverPayoffOctInt hx lx ha la = 39 := by
  decide

/-- `sixBitPrimalScheme` is an obedient direct scheme for `sixBitPrior`. -/
theorem isObedientDirectScheme_sixBitPrimalScheme :
    IsObedientDirectScheme sixBitPrior sixBitPrimalScheme := by
  refine ⟨fun x ↦ ?_, fun a i ↦ ?_⟩
  · simp_rw [sixBitPrimalScheme_apply_toReal, sixBitPrior_apply_toReal]
    rw [sum_fin6Bool_eq_sum_oct
      (fun ha la ↦ ((primalOctInt10 (toHi x) (toLo x) ha la : ℤ) : ℝ) / 10)]
    simp only [← Finset.sum_div, ← Int.cast_sum, primalOctInt10_marginal]
  · rw [isObedientOn_iff]
    have hterm : ∀ x : Fin 6 → Bool,
        (sixBitPrimalScheme (x, a)).toReal * obedienceCoeff i x a =
          ((primalOctInt10 (toHi x) (toLo x) (toHi a) (toLo a) *
            obedienceCoeffOctInt2 i (toHi x) (toLo x) (toHi a) (toLo a) : ℤ) : ℝ) / 20 := by
      intro x
      rw [sixBitPrimalScheme_apply_toReal, obedienceCoeff_eq_cast, Int.cast_mul]
      ring
    simp_rw [hterm]
    rw [sum_fin6Bool_eq_sum_oct
      (fun hx lx ↦ ((primalOctInt10 hx lx (toHi a) (toLo a) *
        obedienceCoeffOctInt2 i hx lx (toHi a) (toLo a) : ℤ) : ℝ) / 20)]
    simp only [← Finset.sum_div, ← Int.cast_sum]
    exact div_nonpos_of_nonpos_of_nonneg
      (Int.cast_nonpos.mpr (primalOctInt10_obedient (toHi a) (toLo a) i))
      (by norm_num)

/-- Expected sender utility of `sixBitPrimalScheme` is `5`. -/
@[simp] theorem senderUtility_sixBitPrimalScheme :
    senderUtility sixBitPrimalScheme = 5 := by
  rw [senderUtility_def, Fintype.sum_prod_type]
  have hterm : ∀ x a : Fin 6 → Bool,
      (sixBitPrimalScheme (x, a)).toReal * senderPayoff a =
        ((primalOctInt10 (toHi x) (toLo x) (toHi a) (toLo a) *
          senderPayoffOctInt (toHi a) (toLo a) : ℤ) : ℝ) / 10 := by
    intro x a
    rw [sixBitPrimalScheme_apply_toReal, senderPayoff_eq_cast, Int.cast_mul]
    ring
  simp_rw [hterm]
  have hinner : ∀ x : Fin 6 → Bool,
      (∑ a : Fin 6 → Bool,
        ((primalOctInt10 (toHi x) (toLo x) (toHi a) (toLo a) *
          senderPayoffOctInt (toHi a) (toLo a) : ℤ) : ℝ) / 10) =
      ∑ ha : Fin 8, ∑ la : Fin 8,
        ((primalOctInt10 (toHi x) (toLo x) ha la * senderPayoffOctInt ha la : ℤ) : ℝ) / 10 :=
    fun x ↦ sum_fin6Bool_eq_sum_oct
      (fun ha la ↦
        ((primalOctInt10 (toHi x) (toLo x) ha la * senderPayoffOctInt ha la : ℤ) : ℝ) / 10)
  simp_rw [hinner]
  rw [sum_fin6Bool_eq_sum_oct
    (fun hx lx ↦ ∑ ha : Fin 8, ∑ la : Fin 8,
      ((primalOctInt10 hx lx ha la * senderPayoffOctInt ha la : ℤ) : ℝ) / 10)]
  simp only [← Finset.sum_div, ← Int.cast_sum, primalOctInt10_senderUtility]
  norm_num

/-- Expected receiver utility of `sixBitPrimalScheme` is `39 / 10`. -/
@[simp] theorem receiverUtility_sixBitPrimalScheme :
    receiverUtility sixBitPrimalScheme = 39 / 10 := by
  rw [receiverUtility_def, Fintype.sum_prod_type]
  have hterm : ∀ x a : Fin 6 → Bool,
      (sixBitPrimalScheme (x, a)).toReal * receiverPayoff x a =
        ((primalOctInt10 (toHi x) (toLo x) (toHi a) (toLo a) *
          receiverPayoffOctInt (toHi x) (toLo x) (toHi a) (toLo a) : ℤ) : ℝ) / 10 := by
    intro x a
    rw [sixBitPrimalScheme_apply_toReal, receiverPayoff_eq_cast, Int.cast_mul]
    ring
  simp_rw [hterm]
  have hinner : ∀ x : Fin 6 → Bool,
      (∑ a : Fin 6 → Bool,
        ((primalOctInt10 (toHi x) (toLo x) (toHi a) (toLo a) *
          receiverPayoffOctInt (toHi x) (toLo x) (toHi a) (toLo a) : ℤ) : ℝ) / 10) =
      ∑ ha : Fin 8, ∑ la : Fin 8,
        ((primalOctInt10 (toHi x) (toLo x) ha la *
          receiverPayoffOctInt (toHi x) (toLo x) ha la : ℤ) : ℝ) / 10 :=
    fun x ↦ sum_fin6Bool_eq_sum_oct
      (fun ha la ↦ ((primalOctInt10 (toHi x) (toLo x) ha la *
        receiverPayoffOctInt (toHi x) (toLo x) ha la : ℤ) : ℝ) / 10)
  simp_rw [hinner]
  rw [sum_fin6Bool_eq_sum_oct
    (fun hx lx ↦ ∑ ha : Fin 8, ∑ la : Fin 8,
      ((primalOctInt10 hx lx ha la * receiverPayoffOctInt hx lx ha la : ℤ) : ℝ) / 10)]
  simp only [← Finset.sum_div, ← Int.cast_sum, primalOctInt10_receiverUtility]
  norm_num

/-- Lemma `lem:six-bit-primal` (`main.tex`, lines 746–754): for the prior `sixBitPrior`,
`sixBitPrimalScheme` is an obedient direct scheme achieving sender utility `5` and receiver
utility `39 / 10`. -/
theorem six_bit_primal :
    IsObedientDirectScheme sixBitPrior sixBitPrimalScheme ∧
    senderUtility sixBitPrimalScheme = 5 ∧
    receiverUtility sixBitPrimalScheme = 39 / 10 :=
  ⟨isObedientDirectScheme_sixBitPrimalScheme,
   senderUtility_sixBitPrimalScheme,
   receiverUtility_sixBitPrimalScheme⟩

/-! ### Lemma `lem:six-bit-dual`: Dual LP certificate for $S^*(\mu^{\mathrm{lb}}) \le 5$ -/

/-- Dual variables $y_x$ on support states (`0` elsewhere, `main.tex`, lines 814–820):
`001 000 ↦ 4`, `010 111 ↦ 6`, `100 011 ↦ 4`, `100 101 ↦ 4`, `100 110 ↦ 4`, `111 000 ↦ 6`. -/
private def dualYOctInt (hx lx : Fin 8) : ℤ :=
  match hx.1, lx.1 with
  | 1, 0 => 4
  | 2, 7 => 6
  | 4, 3 => 4
  | 4, 5 => 4
  | 4, 6 => 4
  | 7, 0 => 6
  | _, _ => 0

/-- Dual multipliers $\lambda_{a, i} \ge 0$ (`main.tex`, lines 821–840, 0-based `i : Fin 6`). -/
private def dualLambdaOctInt (ha la : Fin 8) (i : Fin 6) : ℤ :=
  match ha.1, la.1, i.1 with
  | 3, 7, 1 => 2
  | 5, 7, 2 => 4
  | 5, 7, 3 => 2
  | 5, 7, 4 => 2
  | 5, 7, 5 => 2
  | 6, 7, 1 => 2
  | 7, 3, 1 => 2
  | 7, 5, 1 => 2
  | 7, 6, 1 => 2
  | 7, 7, 0 => 2
  | 7, 7, 2 => 10
  | 7, 7, 3 => 4
  | 7, 7, 4 => 4
  | 7, 7, 5 => 4
  | _, _, _ => 0

private lemma dualLambdaOctInt_nonneg (ha la : Fin 8) (i : Fin 6) :
    0 ≤ dualLambdaOctInt ha la i := by
  decide +revert

private lemma dual_support_ineq_oct (hx lx ha la : Fin 8) (hsupp : 0 < priorOctInt10 hx lx) :
    2 * senderPayoffOctInt ha la ≤
      2 * dualYOctInt hx lx +
        ∑ i : Fin 6, dualLambdaOctInt ha la i * obedienceCoeffOctInt2 i hx lx ha la := by
  decide +revert

private lemma sum_prior_mul_dualY_oct :
    ∑ hx : Fin 8, ∑ lx : Fin 8, priorOctInt10 hx lx * dualYOctInt hx lx = 50 := by
  decide

/-- Dual upper bound on `senderUtility q` for every obedient direct scheme `q` for `sixBitPrior`. -/
private lemma senderUtility_le_five_of_obedient {q : PMF ((Fin 6 → Bool) × (Fin 6 → Bool))}
    (hq : IsObedientDirectScheme sixBitPrior q) :
    senderUtility q ≤ 5 := by
  have hpt : ∀ p : (Fin 6 → Bool) × (Fin 6 → Bool),
      (q p).toReal * senderPayoff p.2 ≤
        (q p).toReal *
          (((dualYOctInt (toHi p.1) (toLo p.1) : ℤ) : ℝ) +
            ∑ i : Fin 6, ((dualLambdaOctInt (toHi p.2) (toLo p.2) i : ℤ) : ℝ) *
              obedienceCoeff i p.1 p.2) := by
    intro ⟨x, a⟩
    by_cases hx : 0 < priorOctInt10 (toHi x) (toLo x)
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hintR :
          ((2 * senderPayoffOctInt (toHi a) (toLo a) : ℤ) : ℝ) ≤
            ((2 * dualYOctInt (toHi x) (toLo x) +
              ∑ i : Fin 6, dualLambdaOctInt (toHi a) (toLo a) i *
                obedienceCoeffOctInt2 i (toHi x) (toLo x) (toHi a) (toLo a) : ℤ) : ℝ) :=
        Int.cast_le.mpr (dual_support_ineq_oct _ _ _ _ hx)
      have hsumR :
          (∑ i : Fin 6, ((dualLambdaOctInt (toHi a) (toLo a) i : ℤ) : ℝ) *
            obedienceCoeff i x a) =
          ((∑ i : Fin 6, dualLambdaOctInt (toHi a) (toLo a) i *
            obedienceCoeffOctInt2 i (toHi x) (toLo x) (toHi a) (toLo a) : ℤ) : ℝ) / 2 := by
        rw [Int.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [obedienceCoeff_eq_cast i x a, Int.cast_mul]
        ring
      rw [senderPayoff_eq_cast, hsumR]
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_ofNat] at hintR
      linarith
    · have hprior0 : (sixBitPrior x).toReal = 0 := by
        rw [sixBitPrior_apply_toReal]
        have hle : priorOctInt10 (toHi x) (toLo x) ≤ 0 := not_lt.mp hx
        have heq : priorOctInt10 (toHi x) (toLo x) = 0 :=
          le_antisymm hle (priorOctInt10_nonneg _ _)
        rw [heq]
        norm_num
      have hq0 : (q (x, a)).toReal = 0 :=
        le_antisymm ((hq.isDirectScheme.toReal_le_prior x a).trans_eq hprior0)
          ENNReal.toReal_nonneg
      rw [hq0, zero_mul, zero_mul]
  have hsum_y :
      (∑ p : (Fin 6 → Bool) × (Fin 6 → Bool),
        (q p).toReal * ((dualYOctInt (toHi p.1) (toLo p.1) : ℤ) : ℝ)) = 5 := by
    have hmarg : ∀ x, ∑ a, (q (x, a)).toReal = (sixBitPrior x).toReal := hq.isDirectScheme
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul, hmarg, sixBitPrior_apply_toReal]
    have hterm : ∀ x : Fin 6 → Bool,
        (((priorOctInt10 (toHi x) (toLo x) : ℤ) : ℝ) / 10) *
          ((dualYOctInt (toHi x) (toLo x) : ℤ) : ℝ) =
        ((priorOctInt10 (toHi x) (toLo x) * dualYOctInt (toHi x) (toLo x) : ℤ) : ℝ) / 10 := by
      intro x
      rw [Int.cast_mul]
      ring
    simp_rw [hterm]
    rw [sum_fin6Bool_eq_sum_oct
      (fun hx lx ↦ ((priorOctInt10 hx lx * dualYOctInt hx lx : ℤ) : ℝ) / 10)]
    simp only [← Finset.sum_div, ← Int.cast_sum, sum_prior_mul_dualY_oct]
    norm_num
  have hsum_lam :
      (∑ p : (Fin 6 → Bool) × (Fin 6 → Bool),
        (q p).toReal * ∑ i : Fin 6,
          ((dualLambdaOctInt (toHi p.2) (toLo p.2) i : ℤ) : ℝ) *
            obedienceCoeff i p.1 p.2) ≤ 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 6 → Bool))
      (t := Finset.univ (α := Fin 6))]
    refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun a _ ↦ ?_
    have hpull :
        (∑ x : Fin 6 → Bool,
          (q (x, a)).toReal *
            (((dualLambdaOctInt (toHi a) (toLo a) i : ℤ) : ℝ) * obedienceCoeff i x a)) =
        ((dualLambdaOctInt (toHi a) (toLo a) i : ℤ) : ℝ) *
          ∑ x : Fin 6 → Bool, (q (x, a)).toReal * obedienceCoeff i x a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hpull]
    exact mul_nonpos_of_nonneg_of_nonpos
      (Int.cast_nonneg (dualLambdaOctInt_nonneg _ _ i))
      (hq.isObedientOn a i)
  calc senderUtility q
      = ∑ p : (Fin 6 → Bool) × (Fin 6 → Bool), (q p).toReal * senderPayoff p.2 := rfl
    _ ≤ ∑ p : (Fin 6 → Bool) × (Fin 6 → Bool),
          (q p).toReal *
            (((dualYOctInt (toHi p.1) (toLo p.1) : ℤ) : ℝ) +
              ∑ i : Fin 6, ((dualLambdaOctInt (toHi p.2) (toLo p.2) i : ℤ) : ℝ) *
                obedienceCoeff i p.1 p.2) :=
        Finset.sum_le_sum fun p _ ↦ hpt p
    _ = (∑ p : (Fin 6 → Bool) × (Fin 6 → Bool),
          (q p).toReal * ((dualYOctInt (toHi p.1) (toLo p.1) : ℤ) : ℝ)) +
        (∑ p : (Fin 6 → Bool) × (Fin 6 → Bool),
          (q p).toReal * ∑ i : Fin 6,
            ((dualLambdaOctInt (toHi p.2) (toLo p.2) i : ℤ) : ℝ) *
              obedienceCoeff i p.1 p.2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ ≤ 5 + 0 := add_le_add (le_of_eq hsum_y) hsum_lam
    _ = 5 := add_zero 5

/-- Lemma `lem:six-bit-dual` (`main.tex`, lines 803–809): `senderOptVal sixBitPrior ≤ 5`. -/
theorem six_bit_dual : senderOptVal sixBitPrior ≤ 5 := by
  rw [senderOptVal_def]
  refine csSup_le ((nonempty_isObedientDirectScheme sixBitPrior).image senderUtility) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact senderUtility_le_five_of_obedient hq

/-! ### Theorem `thm:six-bit-lower-bound`: Exact values and ratio $> 5/4$ -/

private lemma priorMarginalOctInt10 (i : Fin 6) :
    (∑ hx : Fin 8, ∑ lx : Fin 8,
      if octBit hx lx i then priorOctInt10 hx lx else 0) =
      if i = 2 then 4 else 5 := by
  decide +revert

/-- Coordinate marginals of `sixBitPrior` are $(1/2, 1/2, 2/5, 1/2, 1/2, 1/2)$. -/
@[simp] theorem bitMarginal_sixBitPrior (i : Fin 6) :
    bitMarginal sixBitPrior i = if i = 2 then 2 / 5 else 1 / 2 := by
  rw [bitMarginal_def]
  simp_rw [sixBitPrior_apply_toReal]
  have hterm : ∀ x : Fin 6 → Bool,
      (if x i then ((priorOctInt10 (toHi x) (toLo x) : ℤ) : ℝ) / 10 else 0) =
        (((if octBit (toHi x) (toLo x) i then
            priorOctInt10 (toHi x) (toLo x) else 0 : ℤ)) : ℝ) / 10 := by
    intro x
    rw [octBit_toOct x i]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [sum_fin6Bool_eq_sum_oct
    (fun hx lx ↦ (((if octBit hx lx i then priorOctInt10 hx lx else 0 : ℤ)) : ℝ) / 10)]
  simp only [← Finset.sum_div, ← Int.cast_sum, priorMarginalOctInt10 i]
  by_cases hi : i = 2
  · subst hi; norm_num
  · simp only [hi, ↓reduceIte]
    norm_num

/-- Expected number of $1$-coordinates under `sixBitPrior` is `29 / 10`. -/
@[simp] theorem expectedOnes_sixBitPrior : expectedOnes sixBitPrior = 29 / 10 := by
  rw [expectedOnes_def, Fin.sum_univ_six]
  simp only [bitMarginal_sixBitPrior]
  norm_num [show (0 : Fin 6) ≠ 2 by decide, show (1 : Fin 6) ≠ 2 by decide,
    show (3 : Fin 6) ≠ 2 by decide, show (4 : Fin 6) ≠ 2 by decide,
    show (5 : Fin 6) ≠ 2 by decide]

/-- Prior-only receiver utility under `sixBitPrior` is `31 / 10`. -/
@[simp] theorem priorReceiverUtility_sixBitPrior :
    priorReceiverUtility sixBitPrior = 31 / 10 := by
  rw [priorReceiverUtility_def, Fin.sum_univ_six]
  simp only [bitMarginal_sixBitPrior]
  norm_num [show (0 : Fin 6) ≠ 2 by decide, show (1 : Fin 6) ≠ 2 by decide,
    show (3 : Fin 6) ≠ 2 by decide, show (4 : Fin 6) ≠ 2 by decide,
    show (5 : Fin 6) ≠ 2 by decide]

/-- Sender optimal value under `sixBitPrior` is `5`. -/
@[simp] theorem senderOptVal_sixBitPrior : senderOptVal sixBitPrior = 5 :=
  le_antisymm six_bit_dual
    (senderUtility_sixBitPrimalScheme ▸
      senderUtility_le_senderOptVal isObedientDirectScheme_sixBitPrimalScheme)

/-- Sender-receiver utility tradeoff for any direct scheme for `sixBitPrior`. -/
private lemma receiverUtility_add_senderUtility_le_sixBitPrior
    {q : PMF ((Fin 6 → Bool) × (Fin 6 → Bool))} (hq : IsDirectScheme sixBitPrior q) :
    receiverUtility q + senderUtility q ≤ 6 + expectedOnes sixBitPrior := by
  have hexp :
      (∑ x : Fin 6 → Bool, (sixBitPrior x).toReal * senderPayoff x) =
        expectedOnes sixBitPrior := by
    rw [expectedOnes_def]
    simp_rw [senderPayoff_def, Finset.mul_sum, bitMarginal_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> ring
  have hmarg : ∀ x, ∑ a, (q (x, a)).toReal = (sixBitPrior x).toReal := hq
  calc receiverUtility q + senderUtility q
      = ∑ p : (Fin 6 → Bool) × (Fin 6 → Bool),
          (q p).toReal * (receiverPayoff p.1 p.2 + senderPayoff p.2) := by
        rw [receiverUtility_def, senderUtility_def, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ ≤ ∑ p : (Fin 6 → Bool) × (Fin 6 → Bool),
          (q p).toReal * ((6 : ℕ) + senderPayoff p.1) :=
        Finset.sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_left (receiverPayoff_add_senderPayoff_le p.1 p.2)
            ENNReal.toReal_nonneg
    _ = 6 * (∑ p : (Fin 6 → Bool) × (Fin 6 → Bool), (q p).toReal) +
          ∑ x : Fin 6 → Bool, (∑ a : Fin 6 → Bool, (q (x, a)).toReal) * senderPayoff x := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        norm_num
        ring
    _ = 6 + expectedOnes sixBitPrior := by
        rw [PMF.sum_toReal_eq_one q, mul_one]
        simp_rw [hmarg]
        rw [hexp]

/-- Maximum receiver utility among sender-optimal obedient direct schemes for `sixBitPrior` is
`39 / 10`. -/
@[simp] theorem receiverMaxVal_sixBitPrior : receiverMaxVal sixBitPrior = 39 / 10 := by
  refine le_antisymm ?_ ?_
  · rw [receiverMaxVal_def]
    have hne :
        (receiverUtility ''
          {q | IsObedientDirectScheme sixBitPrior q ∧
            senderUtility q = senderOptVal sixBitPrior}).Nonempty :=
      ⟨receiverUtility sixBitPrimalScheme,
       ⟨sixBitPrimalScheme,
        ⟨isObedientDirectScheme_sixBitPrimalScheme,
         by rw [senderUtility_sixBitPrimalScheme, senderOptVal_sixBitPrior]⟩,
        rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨q, ⟨hq, hSq⟩, rfl⟩
    have htrade := receiverUtility_add_senderUtility_le_sixBitPrior hq.isDirectScheme
    rw [hSq, senderOptVal_sixBitPrior, expectedOnes_sixBitPrior] at htrade
    linarith
  · rw [← receiverUtility_sixBitPrimalScheme]
    exact receiverUtility_le_receiverMaxVal isObedientDirectScheme_sixBitPrimalScheme
      (by rw [senderUtility_sixBitPrimalScheme, senderOptVal_sixBitPrior])

/-- Theorem `thm:six-bit-lower-bound` (`main.tex`, lines 869–888): for the six-bit prior
`sixBitPrior`, $R_0(\mu^{\mathrm{lb}}) = 31/10$, $S^*(\mu^{\mathrm{lb}}) = 5$,
$R_{\max}(\mu^{\mathrm{lb}}) = 39/10$, and
$R_{\max}(\mu^{\mathrm{lb}}) / R_0(\mu^{\mathrm{lb}}) = 39/31 > 5/4$. -/
theorem six_bit_lower_bound :
    priorReceiverUtility sixBitPrior = 31 / 10 ∧
    senderOptVal sixBitPrior = 5 ∧
    receiverMaxVal sixBitPrior = 39 / 10 ∧
    receiverMaxVal sixBitPrior / priorReceiverUtility sixBitPrior = 39 / 31 ∧
    (5 : ℝ) / 4 < receiverMaxVal sixBitPrior / priorReceiverUtility sixBitPrior := by
  refine ⟨priorReceiverUtility_sixBitPrior, senderOptVal_sixBitPrior,
    receiverMaxVal_sixBitPrior, ?_, ?_⟩
  · rw [receiverMaxVal_sixBitPrior, priorReceiverUtility_sixBitPrior]
    norm_num
  · rw [receiverMaxVal_sixBitPrior, priorReceiverUtility_sixBitPrior]
    norm_num

end

end Papers.arxiv_2606_22226

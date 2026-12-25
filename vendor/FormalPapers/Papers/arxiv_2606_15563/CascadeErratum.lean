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
public import Papers.arxiv_2606_15563.DelegationCascade

/-!
# Theorem 1 Binary Cascade Equality Counterexample and Sharp Repair

Formalizes the counterexample and sharp repair for the binary memoryless cascade equality claim of
Theorem 1 in `arXiv:2606.15563v1` (Section 1, *Delegation capacity*):

- **General $D$-stage strict bottleneck drop**:
  `governedCascade_capacity_strict_lt_min_of_noisy_stages` proves strict inequality
  $C(P_{\mathrm{chain}}^{(q)}) < \min_w C_w(B_w)$ whenever at least two stages cannot be made
  deterministically noiseless ($0 < \varepsilon_{u,1} \lor B_u < 1$ and
  $0 < \varepsilon_{v,1} \lor B_v < 1$) under all Theorem 1 standing hypotheses.
- **Concrete Definition-1 witness and unachievability separation**:
  `governedCascade_theorem1_equality_counterexample` exhibits a 2-stage Definition-1 pipeline
  ($\sigma_{\mathrm{skill}} = 3/4$, $c = 1/2$, $B = 1/2$, $\varepsilon_0 = 1/4$,
  $\varepsilon_1 = 1/8$) where all Theorem 1 standing hypotheses hold, $0 < \min_v C_v(B_v)$, every
  admissible policy $q \le B$ gives strict inequality on both `governedCascadeChannel` and
  `seqGovernedCascadeChannel`, and a positive rate $R < \min_v C_v(B_v)$ is unachievable under any
  admissible policy $q \le B$.
- **Sharp equality repair**: `governedCascade_capacity_eq_min_of_other_noiseless` proves equality
  $C(P_{\mathrm{chain}}^{(q)}) = \min_v C_v(B_v)$ when all stages $v \ne u$ are fully reviewed
  and deterministically noiseless ($\varepsilon_{v,1} = 0$, $q_v = B_v = 1$) and $q_u = B_u$.

## Main declarations

- `Papers.arxiv_2606_15563.governedCascade_capacity_strict_lt_min_of_noisy_stages`,
- `Papers.arxiv_2606_15563.governedCascade_theorem1_equality_counterexample`,
- `Papers.arxiv_2606_15563.governedCascade_capacity_eq_min_of_other_noiseless`.

## Source correspondence

In `paper_complete.tex` (`arXiv:2606.15563v1`):
- Theorem 1 binary cascade equality claim (lines 812–815 & 851–860):
  `governedCascade_capacity_strict_lt_min_of_noisy_stages`,
  `governedCascade_theorem1_equality_counterexample`,
  `governedCascade_capacity_eq_min_of_other_noiseless`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open Filter Set Topology

namespace Papers.arxiv_2606_15563

/-- **Theorem 1 cascade equality refutation (general $D$-stage)**: under Theorem 1's
standing hypotheses ($0 \le \varepsilon_{v,1} < \varepsilon_{v,0} < 1/2$, $0 \le q_v \le B_v \le
1$), whenever at least two distinct stages $u \ne v$ cannot be made deterministically noiseless
($0 < \varepsilon_{u,1} \lor B_u < 1$ and $0 < \varepsilon_{v,1} \lor B_v < 1$), end-to-end
composed-channel coding gives strict inequality
$C(P_{\mathrm{chain}}^{(q)}) < \min_w C_w(B_w)$. -/
theorem governedCascade_capacity_strict_lt_min_of_noisy_stages (D : ℕ) [NeZero D]
    (ε₀ ε₁ q B : Fin D → ℝ)
    (h1 : ∀ w, 0 ≤ ε₁ w) (h10 : ∀ w, ε₁ w < ε₀ w) (h0 : ∀ w, ε₀ w < 1 / 2)
    (hq0 : ∀ w, 0 ≤ q w) (hqB : ∀ w, q w ≤ B w) (hB1 : ∀ w, B w ≤ 1)
    {u v : Fin D} (huv : u ≠ v) (hu_noisy : 0 < ε₁ u ∨ B u < 1)
    (hv_noisy : 0 < ε₁ v ∨ B v < 1) :
    InformationTheory.infoCapacity
      (governedCascadeChannel D ε₀ ε₁ q (fun w ↦ (h1 w).trans (h10 w).le)
        (fun w ↦ (h0 w).le.trans (by norm_num)) h1 (fun w ↦ (h10 w).le.trans ((h0 w).le.trans
        (by norm_num))) hq0 (fun w ↦ (hqB w).trans (hB1 w))) <
      Finset.univ.inf' Finset.univ_nonempty (fun w ↦ delegationCapacity (ε₀ w) (ε₁ w) (B w)) := by
  classical
  let a₀ : Fin D → Bool := fun w ↦ decide (q w = 1)
  have ha₀_pos : 0 < (cascadeActionPMF D q hq0 (fun w ↦ (hqB w).trans (hB1 w)) a₀).toReal := by
    rw [cascadeActionPMF_apply, ENNReal.toReal_prod]
    refine Finset.prod_pos fun w _ ↦ ?_
    by_cases hqw : q w = 1
    · simp [a₀, hqw]
    · have hlt : q w < 1 := lt_of_le_of_ne ((hqB w).trans (hB1 w)) hqw
      simp only [a₀, hqw, decide_false, governedActionPMF_apply, Bool.false_eq_true, ↓reduceIte,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le)]
      linarith
  let α₀ : Fin D → ℝ := fun w ↦ if a₀ w then ε₁ w else ε₀ w
  have hα₀_0 : ∀ w, 0 ≤ α₀ w := fun w ↦ by
    dsimp [α₀]; split_ifs <;> [exact h1 w; linarith [h1 w, h10 w]]
  have hα₀_half : ∀ w, α₀ w < 1 / 2 := fun w ↦ by
    dsimp [α₀]; split_ifs <;> [exact (h10 w).trans (h0 w); exact h0 w]
  have hα₀_pos : ∀ z : Fin D, (0 < ε₁ z ∨ B z < 1) → 0 < α₀ z := by
    intro z hz
    dsimp [α₀, a₀]
    by_cases hqz : q z = 1
    · have hBz : B z = 1 := le_antisymm (hB1 z) (hqz ▸ hqB z)
      have hz1 : 0 < ε₁ z := hz.resolve_right (by linarith)
      simp [hqz, hz1]
    · simp only [hqz, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (h1 z).trans_lt (h10 z)
  have hu_pos := hα₀_pos u hu_noisy
  have hv_pos := hα₀_pos v hv_noisy
  refine (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ ?_
  have hxor_gt : α₀ w < cascadeBitXor D α₀ := by
    by_cases hwu : w = u
    · subst hwu; exact lt_cascadeBitXor_of_noisy huv hα₀_0 hα₀_half hv_pos
    · exact lt_cascadeBitXor_of_noisy hwu hα₀_0 hα₀_half hu_pos
  have hxor_half : cascadeBitXor D α₀ < 1 / 2 := cascadeBitXor_lt_half_of_lt_half D α₀ hα₀_half
  have hmono := Real.qaryEntropyBase_strictMonoOn (by norm_num : 2 ≤ 2)
  have hstrict :
      (cascadeActionPMF D q hq0 (fun z ↦ (hqB z).trans (hB1 z)) a₀).toReal *
        (1 - Real.qaryEntropyBase 2 (cascadeBitXor D α₀)) <
      (cascadeActionPMF D q hq0 (fun z ↦ (hqB z).trans (hB1 z)) a₀).toReal *
        (1 - Real.qaryEntropyBase 2 (α₀ w)) := by
    have hent : Real.qaryEntropyBase 2 (α₀ w) < Real.qaryEntropyBase 2 (cascadeBitXor D α₀) :=
      hmono ⟨hα₀_0 w, by linarith [hα₀_half w]⟩
        ⟨cascadeBitXor_nonneg D α₀ hα₀_0 (fun z ↦ (hα₀_half z).le.trans (by norm_num)),
          by linarith⟩ hxor_gt
    exact mul_lt_mul_of_pos_left (by linarith) ha₀_pos
  have hle_all : ∀ a : Fin D → Bool,
      (cascadeActionPMF D q hq0 (fun z ↦ (hqB z).trans (hB1 z)) a).toReal *
        (1 - Real.qaryEntropyBase 2 (cascadeBitXor D fun z ↦ if a z then ε₁ z else ε₀ z)) ≤
      (cascadeActionPMF D q hq0 (fun z ↦ (hqB z).trans (hB1 z)) a).toReal *
        (1 - Real.qaryEntropyBase 2 (if a w then ε₁ w else ε₀ w)) := by
    intro a
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    let Wa : Fin D → InformationTheory.DiscreteChannel Bool Bool := fun z ↦
      governedNodeActionChannels (ε₀ z) (ε₁ z) ((h1 z).trans (h10 z).le)
        ((h0 z).le.trans (by norm_num)) (h1 z) ((h10 z).le.trans ((h0 z).le.trans (by norm_num)))
        (a z)
    obtain ⟨W_pre, W_post, hW⟩ := finChainChannel_eq_comp_stage D Wa w
    have hdpi := (infoCapacity_channelComp_le_right W_pre (channelComp (Wa w) W_post)).trans
      (infoCapacity_channelComp_le_left (Wa w) W_post)
    rw [← hW] at hdpi
    have hL : InformationTheory.infoCapacity (finChainChannel D Wa) =
        1 - Real.qaryEntropyBase 2 (cascadeBitXor D fun z ↦ if a z then ε₁ z else ε₀ z) := by
      dsimp [Wa]
      rw [finChainChannel_governedAction, InformationTheory.infoCapacity_binarySymmetricChannel]
    have hR : InformationTheory.infoCapacity (Wa w) =
        1 - Real.qaryEntropyBase 2 (if a w then ε₁ w else ε₀ w) := by
      dsimp [Wa]
      cases a w <;> simp [governedNodeActionChannels_def,
        InformationTheory.infoCapacity_binarySymmetricChannel]
    linarith [hdpi, hL, hR]
  have hsum_lt :
      ∑ a : Fin D → Bool, (cascadeActionPMF D q hq0 (fun z ↦ (hqB z).trans (hB1 z)) a).toReal *
        (1 - Real.qaryEntropyBase 2 (cascadeBitXor D fun z ↦ if a z then ε₁ z else ε₀ z)) <
      ∑ a : Fin D → Bool, (cascadeActionPMF D q hq0 (fun z ↦ (hqB z).trans (hB1 z)) a).toReal *
        (1 - Real.qaryEntropyBase 2 (if a w then ε₁ w else ε₀ w)) :=
    Finset.sum_lt_sum (fun a _ ↦ hle_all a) ⟨a₀, Finset.mem_univ a₀, hstrict⟩
  rw [infoCapacity_governedCascadeChannel]
  calc
    ∑ a : Fin D → Bool, (cascadeActionPMF D q hq0 (fun z ↦ (hqB z).trans (hB1 z)) a).toReal *
        (1 - Real.qaryEntropyBase 2 (cascadeBitXor D fun z ↦ if a z then ε₁ z else ε₀ z))
      < ∑ a : Fin D → Bool, (cascadeActionPMF D q hq0 (fun z ↦ (hqB z).trans (hB1 z)) a).toReal *
          (1 - Real.qaryEntropyBase 2 (if a w then ε₁ w else ε₀ w)) := hsum_lt
    _ = delegationRate (ε₀ w) (ε₁ w) (q w) := sum_cascadeActionPMF_mul_stage ε₀ ε₁ q hq0 _ w
    _ ≤ delegationCapacity (ε₀ w) (ε₁ w) (B w) :=
      delegationRate_le_delegationCapacity (h1 w) (h10 w).le (h0 w).le (hqB w)

private lemma two_stage_cascade_capacity_le_half (q : Fin 2 → ℝ) (hq0 : ∀ v, 0 ≤ q v)
    (hqB : ∀ v, q v ≤ 1 / 2) :
    InformationTheory.infoCapacity (governedCascadeChannel 2 (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 8) q
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      hq0 (fun v ↦ (hqB v).trans (by norm_num))) ≤
    InformationTheory.infoCapacity (governedCascadeChannel 2 (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 8)
      (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)) := by
  let f : Bool → Bool → ℝ := fun b₀ b₁ ↦
    1 - Real.qaryEntropyBase 2
      (InformationTheory.bitXorProb (if b₀ then 1 / 8 else 1 / 4) (if b₁ then 1 / 8 else 1 / 4))
  have hsum_eq : ∀ (r : Fin 2 → ℝ) (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1),
      InformationTheory.infoCapacity (governedCascadeChannel 2 (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 8) r
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
        hr0 hr1) =
      (1 - r 0) * ((1 - r 1) * f false false + r 1 * f false true) +
        r 0 * ((1 - r 1) * f true false + r 1 * f true true) := by
    intro r hr0 hr1
    rw [infoCapacity_governedCascadeChannel]
    let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
      { toFun := fun p i ↦ if i = 0 then p.1 else p.2
        invFun := fun a ↦ (a 0, a 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun a ↦ funext fun i ↦ by fin_cases i <;> rfl }
    have hprod_xor : ∀ p : Bool × Bool,
        (cascadeActionPMF 2 r hr0 hr1 (e p)).toReal *
          (1 - Real.qaryEntropyBase 2 (cascadeBitXor 2 fun v ↦ if e p v then 1 / 8 else 1 / 4)) =
        ((if p.1 then r 0 else 1 - r 0) * (if p.2 then r 1 else 1 - r 1)) * f p.1 p.2 := by
      intro p
      have h0p : e p 0 = p.1 := rfl
      have h1p : e p 1 = p.2 := rfl
      have hprod : (cascadeActionPMF 2 r hr0 hr1 (e p)).toReal =
          (if p.1 then r 0 else 1 - r 0) * (if p.2 then r 1 else 1 - r 1) := by
        rw [cascadeActionPMF_apply, Fin.prod_univ_two, h0p, h1p, governedActionPMF_apply,
          governedActionPMF_apply, ENNReal.toReal_mul]
        have h1_0 : 0 ≤ 1 - r 0 := sub_nonneg.mpr (hr1 0)
        have h1_1 : 0 ≤ 1 - r 1 := sub_nonneg.mpr (hr1 1)
        cases p.1 <;> cases p.2 <;> simp [ENNReal.toReal_ofReal, hr0 0, hr0 1, h1_0, h1_1]
      have hxor : cascadeBitXor 2 (fun v ↦ if e p v then 1 / 8 else 1 / 4) =
          InformationTheory.bitXorProb (if p.1 then 1 / 8 else 1 / 4)
            (if p.2 then 1 / 8 else 1 / 4) := by
        rw [cascadeBitXor_succ, cascadeBitXor_succ, cascadeBitXor_zero]
        simp [InformationTheory.bitXorProb_def, h0p, h1p]
      rw [hprod, hxor]
    rw [← e.sum_comp (fun a ↦ (cascadeActionPMF 2 r hr0 hr1 a).toReal *
      (1 - Real.qaryEntropyBase 2 (cascadeBitXor 2 fun v ↦ if a v then 1 / 8 else 1 / 4)))]
    simp_rw [hprod_xor, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  have hmono := (Real.qaryEntropyBase_strictMonoOn (by norm_num : 2 ≤ 2)).monotoneOn
  have hff : f false false = 1 - Real.qaryEntropyBase 2 (3 / 8) := by
    dsimp [f]; rw [InformationTheory.bitXorProb_def]; norm_num
  have hft : f false true = 1 - Real.qaryEntropyBase 2 (5 / 16) := by
    dsimp [f]; rw [InformationTheory.bitXorProb_def]; norm_num
  have htf : f true false = 1 - Real.qaryEntropyBase 2 (5 / 16) := by
    dsimp [f]; rw [InformationTheory.bitXorProb_def]; norm_num
  have htt : f true true = 1 - Real.qaryEntropyBase 2 (7 / 32) := by
    dsimp [f]; rw [InformationTheory.bitXorProb_def]; norm_num
  have h_38 : Real.qaryEntropyBase 2 (5 / 16 : ℝ) ≤ Real.qaryEntropyBase 2 (3 / 8 : ℝ) :=
    hmono (by norm_num) (by norm_num) (by norm_num)
  have h_516 : Real.qaryEntropyBase 2 (7 / 32 : ℝ) ≤ Real.qaryEntropyBase 2 (5 / 16 : ℝ) :=
    hmono (by norm_num) (by norm_num) (by norm_num)
  have hf_ff_ft : f false false ≤ f false true := by rw [hff, hft]; linarith
  have hf_tf_tt : f true false ≤ f true true := by rw [htf, htt]; linarith
  have hf_ff_tf : f false false ≤ f true false := by rw [hff, htf]; linarith
  have hf_ft_tt : f false true ≤ f true true := by rw [hft, htt]; linarith
  rw [hsum_eq q hq0 (fun v ↦ (hqB v).trans (by norm_num)),
    hsum_eq (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)]
  have h0_nn : 0 ≤ q 0 := hq0 0
  have h1_nn : 0 ≤ 1 - q 0 := by linarith [hqB 0]
  have hd0 : 0 ≤ 1 / 2 - q 0 := sub_nonneg.mpr (hqB 0)
  have hd1 : 0 ≤ 1 / 2 - q 1 := sub_nonneg.mpr (hqB 1)
  have hg1 : 0 ≤ (1 - q 0) * (1 / 2 - q 1) * (f false true - f false false) +
      q 0 * (1 / 2 - q 1) * (f true true - f true false) :=
    add_nonneg
      (mul_nonneg (mul_nonneg h1_nn hd1) (sub_nonneg.mpr hf_ff_ft))
      (mul_nonneg (mul_nonneg h0_nn hd1) (sub_nonneg.mpr hf_tf_tt))
  have hg2 : 0 ≤ (1 / 2 - q 0) * ((1 / 2) * (f true false - f false false) +
      (1 / 2) * (f true true - f false true)) :=
    mul_nonneg hd0 (add_nonneg
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hf_ff_tf))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hf_ft_tt)))
  linarith

/-- **Theorem 1 cascade equality counterexample with standing-hypothesis non-vacuity**:
taking $D = 2$ Definition-1 stages with $\sigma_{\mathrm{skill}} = 3/4$, $c = 1/2$, and budget
$B = 1/2$ ($\varepsilon_0 = 1/4$, $\varepsilon_1 = 1/8$, $0 < \varepsilon_1 < \varepsilon_0 < 1/2$,
$0 < \min_v C_v(B_v)$), every admissible stationary policy $q \le B$ gives strict inequality
$C(P_{\mathrm{chain}}^{(q)}) < \min_v C_v(B_v)$ on both `governedCascadeChannel` and
`seqGovernedCascadeChannel`, and there exists a uniform rate $0 < R < \min_v C_v(B_v)$ that is
not achievable by any admissible policy $q \le B$. -/
theorem governedCascade_theorem1_equality_counterexample :
    let σ_skill : Fin 2 → ℝ := fun _ ↦ 3 / 4
    let c : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let B : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let ε₀ : Fin 2 → ℝ := fun _ ↦ 1 / 4
    let ε₁ : Fin 2 → ℝ := fun _ ↦ 1 / 8
    let Cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun v ↦ delegationCapacity (ε₀ v) (ε₁ v) (B v))
    (∀ v, ε₀ v = unreviewedCrossover (σ_skill v) ∧
      ε₁ v = reviewedCrossover (σ_skill v) (c v)) ∧
    (∀ v, 0 < σ_skill v ∧ σ_skill v < 1 ∧ 0 < c v ∧ c v < 1 ∧
      0 < ε₁ v ∧ ε₁ v < ε₀ v ∧ ε₀ v < 1 / 2 ∧ 0 < B v ∧ B v < 1) ∧
    0 < Cmin ∧
    (∀ (q : Fin 2 → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hqB : ∀ v, q v ≤ B v),
      InformationTheory.infoCapacity (governedCascadeChannel 2 ε₀ ε₁ q (fun _ ↦ by norm_num)
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hq0
        (fun v ↦ (hqB v).trans (by norm_num))) < Cmin ∧
      InformationTheory.infoCapacity (seqGovernedCascadeChannel 2 ε₀ ε₁ q (fun _ ↦ by norm_num)
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hq0
        (fun v ↦ (hqB v).trans (by norm_num))) < Cmin) ∧
    ∃ R : ℝ, 0 < R ∧ R < Cmin ∧
      ∀ (q : Fin 2 → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hqB : ∀ v, q v ≤ B v),
        ¬ InformationTheory.IsAchievableAvgRate
          (governedCascadeChannel 2 ε₀ ε₁ q (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
            (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hq0
            (fun v ↦ (hqB v).trans (by norm_num))) R := by
  intro σ_skill c B ε₀ ε₁ Cmin
  have hdef : ∀ v : Fin 2, ε₀ v = unreviewedCrossover (σ_skill v) ∧
      ε₁ v = reviewedCrossover (σ_skill v) (c v) := by
    intro v
    simp [ε₀, ε₁, σ_skill, c, unreviewedCrossover_def, reviewedCrossover_def]
    norm_num
  have hstand : ∀ v : Fin 2, 0 < σ_skill v ∧ σ_skill v < 1 ∧ 0 < c v ∧ c v < 1 ∧
      0 < ε₁ v ∧ ε₁ v < ε₀ v ∧ ε₀ v < 1 / 2 ∧ 0 < B v ∧ B v < 1 := by
    intro v; simp only [σ_skill, c, B, ε₀, ε₁]; norm_num
  have hCmin_pos : 0 < Cmin := by
    refine (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun v _ ↦ ?_
    simp only [ε₀, ε₁, B, delegationCapacity_def, delegationRate_def]
    have hmono := Real.qaryEntropyBase_strictMonoOn (by norm_num : 2 ≤ 2)
    have h1 : Real.qaryEntropyBase 2 (1 / 4 : ℝ) < Real.qaryEntropyBase 2 (1 / 2 : ℝ) :=
      hmono (by norm_num) (by norm_num) (by norm_num)
    have h2 : Real.qaryEntropyBase 2 (1 / 8 : ℝ) < Real.qaryEntropyBase 2 (1 / 2 : ℝ) :=
      hmono (by norm_num) (by norm_num) (by norm_num)
    rw [Real.qaryEntropyBase_two_half] at h1 h2
    nlinarith
  have hstrict : ∀ (q : Fin 2 → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hqB : ∀ v, q v ≤ B v),
      InformationTheory.infoCapacity (governedCascadeChannel 2 ε₀ ε₁ q (fun _ ↦ by norm_num)
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hq0
        (fun v ↦ (hqB v).trans (by norm_num))) < Cmin ∧
      InformationTheory.infoCapacity (seqGovernedCascadeChannel 2 ε₀ ε₁ q (fun _ ↦ by norm_num)
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hq0
        (fun v ↦ (hqB v).trans (by norm_num))) < Cmin := by
    intro q hq0 hqB
    have hlt := governedCascade_capacity_strict_lt_min_of_noisy_stages 2 ε₀ ε₁ q B
      (fun v ↦ (hstand v).2.2.2.2.1.le) (fun v ↦ (hstand v).2.2.2.2.2.1)
      (fun v ↦ (hstand v).2.2.2.2.2.2.1) hq0 hqB (fun _ ↦ by norm_num)
      (by decide : (0 : Fin 2) ≠ 1) (Or.inl (hstand 0).2.2.2.2.1) (Or.inl (hstand 1).2.2.2.2.1)
    refine ⟨hlt, ?_⟩
    rwa [seqGovernedCascadeChannel_eq_governedCascadeChannel]
  let Cmax : ℝ := InformationTheory.infoCapacity
    (governedCascadeChannel 2 ε₀ ε₁ (fun _ ↦ 1 / 2)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num))
  have hCmax_nn : 0 ≤ Cmax := InformationTheory.infoCapacity_nonneg _
  have hCmax_lt : Cmax < Cmin :=
    (hstrict (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)).1
  refine ⟨hdef, hstand, hCmin_pos, hstrict, (Cmax + Cmin) / 2, by linarith, by linarith, ?_⟩
  intro q hq0 hqB hach
  have hle := hach.le_infoCapacity
  have hle_max : InformationTheory.infoCapacity (governedCascadeChannel 2 ε₀ ε₁ q
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      hq0 (fun v ↦ (hqB v).trans (by norm_num))) ≤ Cmax :=
    two_stage_cascade_capacity_le_half q hq0 hqB
  linarith

/-- **Sharp equality case for general $D$-stage cascades**: when at most one stage $u$ has positive
noise or partial review budget, and all other stages $v \ne u$ are fully reviewed and noiseless
($\varepsilon_{v,1} = 0$, $q_v = B_v = 1$), the $D$-stage cascade capacity at $q_u = B_u$ attains
$\min_v C_v(B_v)$. -/
theorem governedCascade_capacity_eq_min_of_other_noiseless (D : ℕ) [NeZero D] (u : Fin D)
    (ε₀ ε₁ q B : Fin D → ℝ)
    (h0 : ∀ v, 0 ≤ ε₀ v) (h0' : ∀ v, ε₀ v ≤ 1)
    (h1 : ∀ v, 0 ≤ ε₁ v) (h1' : ∀ v, ε₁ v ≤ 1)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1)
    (hu : q u = B u) (hother : ∀ v : Fin D, v ≠ u → ε₁ v = 0 ∧ q v = 1 ∧ B v = 1) :
    InformationTheory.infoCapacity
      (governedCascadeChannel D ε₀ ε₁ q h0 h0' h1 h1' hq0 hq1) =
    Finset.univ.inf' Finset.univ_nonempty (fun v ↦ delegationCapacity (ε₀ v) (ε₁ v) (B v)) := by
  have hBu0 : 0 ≤ B u := hu ▸ hq0 u
  have hBu1 : B u ≤ 1 := hu ▸ hq1 u
  rw [infoCapacity_governedCascadeChannel]
  have hsum : ∑ a : Fin D → Bool, (cascadeActionPMF D q hq0 hq1 a).toReal *
      (1 - Real.qaryEntropyBase 2 (cascadeBitXor D fun v ↦ if a v then ε₁ v else ε₀ v)) =
      delegationCapacity (ε₀ u) (ε₁ u) (B u) := by
    let aT : Fin D → Bool := fun _ ↦ true
    let aF : Fin D → Bool := fun v ↦ if v = u then false else true
    have haTF : aT ≠ aF := fun h ↦ by
      have := congrFun h u
      simp [aT, aF] at this
    have hzero : ∀ a : Fin D → Bool, a ≠ aT → a ≠ aF →
        (cascadeActionPMF D q hq0 hq1 a).toReal = 0 := by
      intro a haT haF
      have hex : ∃ v : Fin D, v ≠ u ∧ a v = false := by
        by_contra hnone
        push Not at hnone
        have htrue : ∀ v : Fin D, v ≠ u → a v = true := fun v hv ↦ by
          cases hav : a v
          · exact False.elim (hnone v hv hav)
          · rfl
        by_cases hau : a u = true
        · exact haT (funext fun v ↦ by by_cases hv : v = u <;> simp [aT, hv, hau, htrue])
        · have hauF : a u = false := Bool.eq_false_iff.mpr hau
          exact haF (funext fun v ↦ by by_cases hv : v = u <;> simp [aF, hv, hauF, htrue])
      obtain ⟨v, hvu, hav⟩ := hex
      have hqv : q v = 1 := (hother v hvu).2.1
      rw [cascadeActionPMF_apply, ENNReal.toReal_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      simp [governedActionPMF_apply, hav, hqv]
    have haT_val : (cascadeActionPMF D q hq0 hq1 aT).toReal = B u := by
      rw [cascadeActionPMF_apply, ENNReal.toReal_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
      have hrest : ∏ v ∈ Finset.univ.erase u,
          (governedActionPMF (q v) (hq0 v) (hq1 v) (aT v)).toReal = 1 := by
        refine Finset.prod_eq_one fun v hv ↦ ?_
        have hqv : q v = 1 := (hother v (Finset.ne_of_mem_erase hv)).2.1
        simp [aT, governedActionPMF_apply, hqv]
      rw [hrest, mul_one]
      simp [aT, governedActionPMF_apply, hu, ENNReal.toReal_ofReal hBu0]
    have haF_val : (cascadeActionPMF D q hq0 hq1 aF).toReal = 1 - B u := by
      rw [cascadeActionPMF_apply, ENNReal.toReal_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
      have hrest : ∏ v ∈ Finset.univ.erase u,
          (governedActionPMF (q v) (hq0 v) (hq1 v) (aF v)).toReal = 1 := by
        refine Finset.prod_eq_one fun v hv ↦ ?_
        have hvu := Finset.ne_of_mem_erase hv
        have hqv : q v = 1 := (hother v hvu).2.1
        simp [aF, hvu, governedActionPMF_apply, hqv]
      rw [hrest, mul_one]
      simp [aF, governedActionPMF_apply, hu, ENNReal.toReal_ofReal (sub_nonneg.mpr hBu1)]
    have hxorT : cascadeBitXor D (fun v ↦ if aT v then ε₁ v else ε₀ v) = ε₁ u := by
      simpa [aT] using cascadeBitXor_eq_of_other_zero (α := fun v ↦ if aT v then ε₁ v else ε₀ v)
        u (fun v hv ↦ by simp [aT, (hother v hv).1])
    have hxorF : cascadeBitXor D (fun v ↦ if aF v then ε₁ v else ε₀ v) = ε₀ u := by
      simpa [aF] using cascadeBitXor_eq_of_other_zero (α := fun v ↦ if aF v then ε₁ v else ε₀ v)
        u (fun v hv ↦ by simp [aF, hv, (hother v hv).1])
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ aT),
      ← Finset.add_sum_erase (Finset.univ.erase aT) _
        (Finset.mem_erase.mpr ⟨haTF.symm, Finset.mem_univ aF⟩)]
    have hrest0 : ∑ a ∈ (Finset.univ.erase aT).erase aF,
        (cascadeActionPMF D q hq0 hq1 a).toReal *
          (1 - Real.qaryEntropyBase 2 (cascadeBitXor D fun v ↦ if a v then ε₁ v else ε₀ v)) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        rw [hzero a (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha))
          (Finset.ne_of_mem_erase ha), zero_mul]
    rw [hrest0, add_zero, haT_val, haF_val, hxorT, hxorF, delegationCapacity_def,
      delegationRate_def]
    ring
  have hmin :
      Finset.univ.inf' Finset.univ_nonempty (fun v ↦ delegationCapacity (ε₀ v) (ε₁ v) (B v)) =
      delegationCapacity (ε₀ u) (ε₁ u) (B u) := by
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ u)) ?_
    refine Finset.le_inf' Finset.univ_nonempty _ fun v _ ↦ ?_
    by_cases hvu : v = u
    · subst hvu; exact le_rfl
    · obtain ⟨hε1v, _, hBv⟩ := hother v hvu
      simp only [delegationCapacity_def, delegationRate_def, hBv, hε1v, Real.qaryEntropyBase_zero]
      have h0_nn : 0 ≤ Real.qaryEntropyBase 2 (ε₀ u) :=
        Real.qaryEntropyBase_nonneg 2 (h0 u) (h0' u)
      have h1_nn : 0 ≤ Real.qaryEntropyBase 2 (ε₁ u) :=
        Real.qaryEntropyBase_nonneg 2 (h1 u) (h1' u)
      nlinarith
  rw [hsum, hmin]

end Papers.arxiv_2606_15563
end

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
public import Papers.arxiv_2606_15563.DelegationCapacity
public import Papers.arxiv_2606_15563.SerialChannels

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# General $D$-Stage Governed Delegation Cascades and Bottleneck Bound

Formalizes the multi-stage governed cascade channel and Theorem 1 bottleneck upper bound of
`arXiv:2606.15563v1` (Section 1, *Delegation capacity*; serial composition and DPI live in
`SerialChannels`, the Theorem 1 equality counterexample and sharp noiseless repair live in
`CascadeErratum`, and the Remark (DAGs) cut-set bound lives in `DelegationCutSet`):

- **Product governance-log PMF**: `cascadeActionPMF`, `cascadeActionPMF_apply`, and marginal
  `cascadeActionPMF_map_eval`.
- **$D$-stage BSC chain & folded crossover**: `finChainChannel`, `finChainChannel_eq_comp_stage`,
  `cascadeBitXor`, polarization identity `one_sub_two_mul_cascadeBitXor`, strict noise growth
  `lt_cascadeBitXor_of_noisy`, noiseless stage collapse `cascadeBitXor_eq_of_other_zero`, and
  `finChainChannel_binarySymmetricChannel`.
- **Revealed-action and sequential $D$-stage cascade equivalence**: `governedCascadeChannel`,
  `seqGovernedCascadeChannel`, and `seqGovernedCascadeChannel_eq_governedCascadeChannel`.
- **Exact cascade capacity and Theorem 1 bottleneck bound**: `infoCapacity_governedCascadeChannel`,
  `infoCapacity_governedCascadeChannel_le_min`, and `infoCapacity_seqGovernedCascadeChannel_le_min`.

## Main declarations

- `Papers.arxiv_2606_15563.cascadeActionPMF`,
  `Papers.arxiv_2606_15563.cascadeActionPMF_map_eval`.
- `Papers.arxiv_2606_15563.finChainChannel`,
  `Papers.arxiv_2606_15563.finChainChannel_eq_comp_stage`,
  `Papers.arxiv_2606_15563.cascadeBitXor`,
  `Papers.arxiv_2606_15563.one_sub_two_mul_cascadeBitXor`,
  `Papers.arxiv_2606_15563.finChainChannel_binarySymmetricChannel`.
- `Papers.arxiv_2606_15563.governedCascadeChannel`,
  `Papers.arxiv_2606_15563.seqGovernedCascadeChannel`,
  `Papers.arxiv_2606_15563.seqGovernedCascadeChannel_eq_governedCascadeChannel`,
  `Papers.arxiv_2606_15563.infoCapacity_governedCascadeChannel`,
  `Papers.arxiv_2606_15563.infoCapacity_governedCascadeChannel_le_min`,
  `Papers.arxiv_2606_15563.infoCapacity_seqGovernedCascadeChannel_le_min`.

## Source correspondence

In `paper_complete.tex` (`arXiv:2606.15563v1`):
- Theorem 1 cascade bottleneck bound (lines 812–815 & 851–860): `governedCascadeChannel`,
  `seqGovernedCascadeChannel`, `infoCapacity_governedCascadeChannel`,
  `infoCapacity_governedCascadeChannel_le_min`, `infoCapacity_seqGovernedCascadeChannel_le_min`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open Filter Set Topology

namespace Papers.arxiv_2606_15563

/-- Product PMF over `Fin D → Bool` of independent Bernoulli($q_v$) stage review actions. -/
def cascadeActionPMF (D : ℕ) (q : Fin D → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) :
    PMF (Fin D → Bool) :=
  PMF.pi fun v ↦ governedActionPMF (q v) (hq0 v) (hq1 v)

/-- Definitional unfolding of `cascadeActionPMF`. -/
lemma cascadeActionPMF_def (D : ℕ) (q : Fin D → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) :
    cascadeActionPMF D q hq0 hq1 = PMF.pi fun v ↦ governedActionPMF (q v) (hq0 v) (hq1 v) := by
  rfl

/-- Pointwise evaluation of `cascadeActionPMF`. -/
@[simp, grind =]
theorem cascadeActionPMF_apply (D : ℕ) (q : Fin D → ℝ) (hq0 : ∀ v, 0 ≤ q v)
    (hq1 : ∀ v, q v ≤ 1) (a : Fin D → Bool) :
    cascadeActionPMF D q hq0 hq1 a =
      ∏ v : Fin D, governedActionPMF (q v) (hq0 v) (hq1 v) (a v) :=
  PMF.pi_apply _ a

/-- The coordinate-$v$ marginal of `cascadeActionPMF` equals `governedActionPMF (q v)`. -/
theorem cascadeActionPMF_map_eval {D : ℕ} (q : Fin D → ℝ) (hq0 : ∀ v, 0 ≤ q v)
    (hq1 : ∀ v, q v ≤ 1) (v : Fin D) :
    (cascadeActionPMF D q hq0 hq1).map (fun a ↦ a v) =
      governedActionPMF (q v) (hq0 v) (hq1 v) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos v).ne'
  subst hm
  ext b
  rw [PMF.map_apply, tsum_fintype]
  have hnorm :
      (∑ a : Fin m.succ → Bool, @ite ENNReal (b = a v) (Classical.propDecidable _)
        (cascadeActionPMF m.succ q hq0 hq1 a) 0) =
      ∑ a : Fin m.succ → Bool, if b = a v then cascadeActionPMF m.succ q hq0 hq1 a else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : b = a v <;> simp [h]
  rw [hnorm]
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun x ↦ v.insertNth x.1 x.2
      invFun := fun a ↦ (a v, v.removeNth a)
      left_inv := fun ⟨b₀, f⟩ ↦ Prod.ext
        (Fin.insertNth_apply_same (α := fun _ ↦ Bool) v b₀ f)
        (Fin.removeNth_insertNth (α := fun _ ↦ Bool) v b₀ f)
      right_inv := fun a ↦ by
        change v.insertNth (a v) (v.removeNth a) = a
        rw [Fin.insertNth_removeNth, Function.update_eq_self] }
  rw [← e.sum_comp (fun a ↦ if b = a v then cascadeActionPMF m.succ q hq0 hq1 a else 0)]
  have he_v : ∀ x : Bool × (Fin m → Bool), e x v = x.1 := fun x ↦
    Fin.insertNth_apply_same (α := fun _ ↦ Bool) v x.1 x.2
  have hprod : ∀ x : Bool × (Fin m → Bool),
      cascadeActionPMF m.succ q hq0 hq1 (e x) =
        governedActionPMF (q v) (hq0 v) (hq1 v) x.1 *
          ∏ j : Fin m, governedActionPMF (q (v.succAbove j)) (hq0 _) (hq1 _) (x.2 j) :=
    fun x ↦ by
      rw [cascadeActionPMF_apply, Fin.prod_univ_succAbove _ v]
      simp [e, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hsum1 : ∑ y : Fin m → Bool,
      ∏ j : Fin m, governedActionPMF (q (v.succAbove j)) (hq0 _) (hq1 _) (y j) = 1 := by
    rw [← Fintype.prod_sum
      (fun j (z : Bool) ↦ governedActionPMF (q (v.succAbove j)) (hq0 _) (hq1 _) z)]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simpa [tsum_fintype] using (governedActionPMF (q (v.succAbove j)) (hq0 _) (hq1 _)).tsum_coe
  have hinner : ∀ x₁ : Bool,
      ∑ x₂ : Fin m → Bool, (if b = x₁ then
        governedActionPMF (q v) (hq0 v) (hq1 v) x₁ *
          ∏ j : Fin m, governedActionPMF (q (v.succAbove j)) (hq0 _) (hq1 _) (x₂ j)
      else 0) = if b = x₁ then governedActionPMF (q v) (hq0 v) (hq1 v) x₁ else 0 := by
    intro x₁
    by_cases hbx : b = x₁
    · simp only [hbx, ↓reduceIte, ← Finset.mul_sum, hsum1, mul_one]
    · simp [hbx]
  simp_rw [he_v, hprod, Fintype.sum_prod_type, hinner, Fintype.sum_bool]
  cases b <;> simp

/-- Serial composition of `D` binary discrete channels `W : Fin D → DiscreteChannel Bool Bool`.
-/
def finChainChannel : ∀ D : ℕ, (Fin D → InformationTheory.DiscreteChannel Bool Bool) →
    InformationTheory.DiscreteChannel Bool Bool
  | 0, _ => PMF.pure
  | D + 1, W => channelComp (finChainChannel D (fun i ↦ W i.castSucc)) (W (Fin.last D))

@[simp]
theorem finChainChannel_zero (W : Fin 0 → InformationTheory.DiscreteChannel Bool Bool) :
    finChainChannel 0 W = PMF.pure := by rfl

@[simp]
theorem finChainChannel_succ (D : ℕ)
    (W : Fin (D + 1) → InformationTheory.DiscreteChannel Bool Bool) :
    finChainChannel (D + 1) W =
      channelComp (finChainChannel D (fun i ↦ W i.castSucc)) (W (Fin.last D)) := by rfl

/-- Any stage `v : Fin D` factors out of `finChainChannel D W` as `W_pre ∘ W v ∘ W_post`. -/
theorem finChainChannel_eq_comp_stage : ∀ (D : ℕ)
    (W : Fin D → InformationTheory.DiscreteChannel Bool Bool) (v : Fin D),
    ∃ W_pre W_post : InformationTheory.DiscreteChannel Bool Bool,
      finChainChannel D W = channelComp W_pre (channelComp (W v) W_post)
  | 0, _, v => Fin.elim0 v
  | D + 1, W, v => by
    refine Fin.lastCases ?_ (fun i ↦ ?_) v
    · exact ⟨finChainChannel D (fun j ↦ W j.castSucc), PMF.pure, by
        simp [channelComp_pure_right]⟩
    · obtain ⟨W_pre, W_post, hW⟩ :=
        finChainChannel_eq_comp_stage D (fun j ↦ W j.castSucc) i
      refine ⟨W_pre, channelComp W_post (W (Fin.last D)), ?_⟩
      rw [finChainChannel_succ, hW, channelComp_assoc, channelComp_assoc]

/-- Folded crossover probability $\alpha_0 \star \cdots \star \alpha_{D-1}$ for a $D$-stage BSC
cascade. -/
def cascadeBitXor : ∀ D : ℕ, (Fin D → ℝ) → ℝ
  | 0, _ => 0
  | D + 1, α =>
    InformationTheory.bitXorProb (cascadeBitXor D (fun i ↦ α i.castSucc)) (α (Fin.last D))

@[simp]
theorem cascadeBitXor_zero (α : Fin 0 → ℝ) : cascadeBitXor 0 α = 0 := by rfl

@[simp]
theorem cascadeBitXor_succ (D : ℕ) (α : Fin (D + 1) → ℝ) :
    cascadeBitXor (D + 1) α =
      InformationTheory.bitXorProb (cascadeBitXor D (fun i ↦ α i.castSucc)) (α (Fin.last D)) := by
  rfl

/-- Exact polarization identity $1 - 2(\alpha_0 \star \cdots \star \alpha_{D-1}) =
\prod_{v} (1 - 2\alpha_v)$. -/
theorem one_sub_two_mul_cascadeBitXor : ∀ (D : ℕ) (α : Fin D → ℝ),
    1 - 2 * cascadeBitXor D α = ∏ v : Fin D, (1 - 2 * α v)
  | 0, _ => by simp
  | D + 1, α => by
    rw [cascadeBitXor_succ, Fin.prod_univ_castSucc, ← one_sub_two_mul_cascadeBitXor D _,
      InformationTheory.bitXorProb_def]
    ring

/-- If every stage crossover probability lies in $[0, 1]$, then so does `cascadeBitXor D α`. -/
theorem cascadeBitXor_mem_Icc : ∀ (D : ℕ) (α : Fin D → ℝ),
    (∀ v, α v ∈ Icc (0 : ℝ) 1) → cascadeBitXor D α ∈ Icc (0 : ℝ) 1
  | 0, _, _ => ⟨le_rfl, zero_le_one⟩
  | D + 1, α, hα => by
    have ih := cascadeBitXor_mem_Icc D (fun i ↦ α i.castSucc) fun i ↦ hα i.castSucc
    rw [cascadeBitXor_succ]
    exact ⟨InformationTheory.bitXorProb_nonneg ih.1 ih.2 (hα _).1 (hα _).2,
      InformationTheory.bitXorProb_le_one ih.1 ih.2 (hα _).1 (hα _).2⟩

theorem cascadeBitXor_nonneg (D : ℕ) (α : Fin D → ℝ)
    (h0 : ∀ v, 0 ≤ α v) (h1 : ∀ v, α v ≤ 1) : 0 ≤ cascadeBitXor D α :=
  (cascadeBitXor_mem_Icc D α fun v ↦ ⟨h0 v, h1 v⟩).1

theorem cascadeBitXor_le_one (D : ℕ) (α : Fin D → ℝ)
    (h0 : ∀ v, 0 ≤ α v) (h1 : ∀ v, α v ≤ 1) : cascadeBitXor D α ≤ 1 :=
  (cascadeBitXor_mem_Icc D α fun v ↦ ⟨h0 v, h1 v⟩).2

/-- If every stage has crossover probability $< 1/2$, then `cascadeBitXor D α < 1/2`. -/
theorem cascadeBitXor_lt_half_of_lt_half (D : ℕ) (α : Fin D → ℝ)
    (hhalf : ∀ v, α v < 1 / 2) : cascadeBitXor D α < 1 / 2 := by
  have hprod : 0 < ∏ v : Fin D, (1 - 2 * α v) :=
    Finset.prod_pos fun v _ ↦ by linarith [hhalf v]
  rw [← one_sub_two_mul_cascadeBitXor] at hprod
  linarith

/-- If every stage has crossover probability in $[0, 1/2)$ and some other stage $v \ne u$ has
strictly positive noise $\alpha_v > 0$, then $\alpha_u < \alpha_0 \star \cdots \star \alpha_{D-1}$.
-/
theorem lt_cascadeBitXor_of_noisy {D : ℕ} {α : Fin D → ℝ} {u v : Fin D} (huv : u ≠ v)
    (h0 : ∀ w, 0 ≤ α w) (hhalf : ∀ w, α w < 1 / 2) (hv : 0 < α v) :
    α u < cascadeBitXor D α := by
  have hmem_v : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hrest_le : ∏ w ∈ (Finset.univ.erase u).erase v, (1 - 2 * α w) ≤ 1 :=
    Finset.prod_le_one (fun w _ ↦ by linarith [hhalf w]) (fun w _ ↦ by linarith [h0 w])
  have herase_lt : ∏ w ∈ Finset.univ.erase u, (1 - 2 * α w) < 1 := by
    rw [← Finset.mul_prod_erase _ _ hmem_v]
    exact (mul_le_of_le_one_right (by linarith [hhalf v]) hrest_le).trans_lt (by linarith)
  have hprod : 1 - 2 * cascadeBitXor D α < 1 - 2 * α u := by
    rw [one_sub_two_mul_cascadeBitXor, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
    exact mul_lt_of_lt_one_right (by linarith [hhalf u]) herase_lt
  linarith

/-- If every stage $v \ne u$ is noiseless ($\alpha_v = 0$), then `cascadeBitXor D α = α u`. -/
theorem cascadeBitXor_eq_of_other_zero {D : ℕ} {α : Fin D → ℝ} (u : Fin D)
    (hother : ∀ v : Fin D, v ≠ u → α v = 0) : cascadeBitXor D α = α u := by
  have hprod : 1 - 2 * cascadeBitXor D α = 1 - 2 * α u := by
    rw [one_sub_two_mul_cascadeBitXor, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
    have h1 : ∏ v ∈ Finset.univ.erase u, (1 - 2 * α v) = 1 :=
      Finset.prod_eq_one fun v hv ↦ by rw [hother v (Finset.ne_of_mem_erase hv)]; ring
    rw [h1, mul_one]
  linarith

/-- Serial composition of `D` binary symmetric channels $\mathrm{BSC}(\alpha_v)$ equals
$\mathrm{BSC}(\alpha_0 \star \cdots \star \alpha_{D-1})$. -/
theorem finChainChannel_binarySymmetricChannel : ∀ (D : ℕ) (α : Fin D → ℝ)
    (h0 : ∀ v, 0 ≤ α v) (h1 : ∀ v, α v ≤ 1),
    finChainChannel D (fun v ↦ InformationTheory.binarySymmetricChannel (α v) (h0 v) (h1 v)) =
      InformationTheory.binarySymmetricChannel (cascadeBitXor D α)
        (cascadeBitXor_nonneg D α h0 h1) (cascadeBitXor_le_one D α h0 h1)
  | 0, _, _, _ => by
    ext x y
    rw [finChainChannel_zero]
    cases x <;> cases y <;>
      simp [InformationTheory.binarySymmetricChannel_apply, cascadeBitXor_zero]
  | D + 1, α, h0, h1 => by
    have ih := finChainChannel_binarySymmetricChannel D (fun i ↦ α i.castSucc)
      (fun i ↦ h0 i.castSucc) (fun i ↦ h1 i.castSucc)
    rw [finChainChannel_succ, ih, channelComp_binarySymmetricChannel]
    rfl

/-- Revealed-action $D$-stage governed delegation cascade $X \mapsto (Y_D, A_1, \dots, A_D)$:
each stage $v$ samples an independent review action $A_v \sim \mathrm{Bern}(q_v)$ recorded in the
governance log `a : Fin D → Bool`, and the task bit traverses the induced $D$-stage BSC cascade. -/
def governedCascadeChannel (D : ℕ) (ε₀ ε₁ q : Fin D → ℝ)
    (h0 : ∀ v, 0 ≤ ε₀ v) (h0' : ∀ v, ε₀ v ≤ 1)
    (h1 : ∀ v, 0 ≤ ε₁ v) (h1' : ∀ v, ε₁ v ≤ 1)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) :
    InformationTheory.DiscreteChannel Bool (Bool × (Fin D → Bool)) :=
  InformationTheory.stateAwareChannel (cascadeActionPMF D q hq0 hq1)
    (fun a ↦ finChainChannel D fun v ↦
      governedNodeActionChannels (ε₀ v) (ε₁ v) (h0 v) (h0' v) (h1 v) (h1' v) (a v))

/-- Definitional unfolding of `governedCascadeChannel`. -/
lemma governedCascadeChannel_def (D : ℕ) (ε₀ ε₁ q : Fin D → ℝ)
    (h0 : ∀ v, 0 ≤ ε₀ v) (h0' : ∀ v, ε₀ v ≤ 1)
    (h1 : ∀ v, 0 ≤ ε₁ v) (h1' : ∀ v, ε₁ v ≤ 1)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) :
    governedCascadeChannel D ε₀ ε₁ q h0 h0' h1 h1' hq0 hq1 =
      InformationTheory.stateAwareChannel (cascadeActionPMF D q hq0 hq1)
        (fun a ↦ finChainChannel D fun v ↦
          governedNodeActionChannels (ε₀ v) (ε₁ v) (h0 v) (h0' v) (h1 v) (h1' v) (a v)) := by
  rfl

/-- Sequential stage-by-stage construction of the $D$-stage governed delegation cascade carrying
along the accumulated governance log `(A_0, \dots, A_{D-1})`. -/
def seqGovernedCascadeChannel : ∀ (D : ℕ) (ε₀ ε₁ q : Fin D → ℝ),
    (∀ v, 0 ≤ ε₀ v) → (∀ v, ε₀ v ≤ 1) →
    (∀ v, 0 ≤ ε₁ v) → (∀ v, ε₁ v ≤ 1) →
    (∀ v, 0 ≤ q v) → (∀ v, q v ≤ 1) →
    InformationTheory.DiscreteChannel Bool (Bool × (Fin D → Bool))
  | 0, _, _, _, _, _, _, _, _, _ => fun x ↦ PMF.pure (x, Fin.elim0)
  | D + 1, ε₀, ε₁, q, h0, h0', h1, h1', hq0, hq1 =>
    channelComp
      (seqGovernedCascadeChannel D (fun i ↦ ε₀ i.castSucc) (fun i ↦ ε₁ i.castSucc)
        (fun i ↦ q i.castSucc) (fun i ↦ h0 i.castSucc) (fun i ↦ h0' i.castSucc)
        (fun i ↦ h1 i.castSucc) (fun i ↦ h1' i.castSucc) (fun i ↦ hq0 i.castSucc)
        (fun i ↦ hq1 i.castSucc))
      (fun ya ↦ (governedNodeChannel (ε₀ (Fin.last D)) (ε₁ (Fin.last D)) (q (Fin.last D))
        (h0 _) (h0' _) (h1 _) (h1' _) (hq0 _) (hq1 _) ya.1).map fun yb ↦
          (yb.1, Fin.snoc ya.2 yb.2))

/-- The sequential stage-by-stage cascade channel equals `governedCascadeChannel`. -/
theorem seqGovernedCascadeChannel_eq_governedCascadeChannel : ∀ (D : ℕ) (ε₀ ε₁ q : Fin D → ℝ)
    (h0 : ∀ v, 0 ≤ ε₀ v) (h0' : ∀ v, ε₀ v ≤ 1)
    (h1 : ∀ v, 0 ≤ ε₁ v) (h1' : ∀ v, ε₁ v ≤ 1)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1),
    seqGovernedCascadeChannel D ε₀ ε₁ q h0 h0' h1 h1' hq0 hq1 =
      governedCascadeChannel D ε₀ ε₁ q h0 h0' h1 h1' hq0 hq1
  | 0, ε₀, ε₁, q, h0, h0', h1, h1', hq0, hq1 => by
    ext x ⟨y, a⟩
    rw [Subsingleton.elim a Fin.elim0]
    simp only [seqGovernedCascadeChannel, governedCascadeChannel_def,
      InformationTheory.stateAwareChannel_apply, cascadeActionPMF_apply,
      finChainChannel_zero, PMF.pure_apply, Prod.mk.injEq, and_true]
    cases x <;> cases y <;> simp
  | D + 1, ε₀, ε₁, q, h0, h0', h1, h1', hq0, hq1 => by
    have ih := seqGovernedCascadeChannel_eq_governedCascadeChannel D
      (fun i ↦ ε₀ i.castSucc) (fun i ↦ ε₁ i.castSucc) (fun i ↦ q i.castSucc)
      (fun i ↦ h0 i.castSucc) (fun i ↦ h0' i.castSucc) (fun i ↦ h1 i.castSucc)
      (fun i ↦ h1' i.castSucc) (fun i ↦ hq0 i.castSucc) (fun i ↦ hq1 i.castSucc)
    ext x ⟨y, a⟩
    let a' : Fin D → Bool := fun i ↦ a i.castSucc
    let b : Bool := a (Fin.last D)
    have ha_eq : Fin.snoc a' b = a := by
      ext i; exact Fin.lastCases (by simp [b]) (fun j ↦ by simp [a']) i
    have hsnoc_iff : ∀ (ya2 : Fin D → Bool) (yb2 : Bool),
        Fin.snoc ya2 yb2 = a ↔ ya2 = a' ∧ yb2 = b := by
      intro ya2 yb2; constructor
      · intro h
        refine ⟨funext fun i ↦ ?_, ?_⟩
        · simpa [a'] using congrFun h i.castSucc
        · simpa [b] using congrFun h (Fin.last D)
      · rintro ⟨rfl, rfl⟩; exact ha_eq
    simp only [seqGovernedCascadeChannel, channelComp_def, PMF.bind_apply, tsum_fintype,
      Fintype.sum_prod_type]
    have hmap_zero : ∀ y_mid : Bool, ∀ ya2 : Fin D → Bool, ya2 ≠ a' →
        ((governedNodeChannel (ε₀ (Fin.last D)) (ε₁ (Fin.last D)) (q (Fin.last D))
          (h0 _) (h0' _) (h1 _) (h1' _) (hq0 _) (hq1 _) y_mid).map fun yb ↦
            (yb.1, Fin.snoc ya2 yb.2)) (y, a) = 0 := by
      intro y_mid ya2 hne
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
      intro yb _
      split_ifs with h
      · have hsnoc : Fin.snoc ya2 yb.2 = a := (Prod.mk.inj h).2.symm
        exact False.elim (hne ((hsnoc_iff ya2 yb.2).mp hsnoc).1)
      · rfl
    have hmap_a' : ∀ y_mid : Bool,
        ((governedNodeChannel (ε₀ (Fin.last D)) (ε₁ (Fin.last D)) (q (Fin.last D))
          (h0 _) (h0' _) (h1 _) (h1' _) (hq0 _) (hq1 _) y_mid).map fun yb ↦
            (yb.1, Fin.snoc a' yb.2)) (y, a) =
        governedNodeChannel (ε₀ (Fin.last D)) (ε₁ (Fin.last D)) (q (Fin.last D))
          (h0 _) (h0' _) (h1 _) (h1' _) (hq0 _) (hq1 _) y_mid (y, b) := by
      intro y_mid
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (y, b)]
      · simp [ha_eq]
      · intro yb _ hne
        split_ifs with h
        · have h1 : yb.1 = y := (Prod.mk.inj h).1.symm
          have h2 : yb.2 = b := ((hsnoc_iff a' yb.2).mp (Prod.mk.inj h).2.symm).2
          exact False.elim (hne (Prod.ext h1 h2))
        · rfl
      · simp
    calc
      ∑ y_mid : Bool, ∑ ya2 : Fin D → Bool,
          seqGovernedCascadeChannel D _ _ _ _ _ _ _ _ _ x (y_mid, ya2) *
            ((governedNodeChannel _ _ _ _ _ _ _ _ _ y_mid).map fun yb ↦
              (yb.1, Fin.snoc ya2 yb.2)) (y, a)
        = ∑ y_mid : Bool,
            seqGovernedCascadeChannel D _ _ _ _ _ _ _ _ _ x (y_mid, a') *
              governedNodeChannel _ _ _ _ _ _ _ _ _ y_mid (y, b) := by
          refine Finset.sum_congr rfl fun y_mid _ ↦ ?_
          rw [Finset.sum_eq_single a']
          · rw [hmap_a']
          · intro ya2 _ hne; rw [hmap_zero y_mid ya2 hne, mul_zero]
          · simp
      _ = ∑ y_mid : Bool,
            (cascadeActionPMF D (fun i ↦ q i.castSucc) _ _ a' *
              finChainChannel D (fun i ↦ governedNodeActionChannels (ε₀ i.castSucc)
                (ε₁ i.castSucc) (h0 _) (h0' _) (h1 _) (h1' _) (a' i)) x y_mid) *
            (governedActionPMF (q (Fin.last D)) (hq0 _) (hq1 _) b *
              governedNodeActionChannels (ε₀ (Fin.last D)) (ε₁ (Fin.last D))
                (h0 _) (h0' _) (h1 _) (h1' _) b y_mid y) := by
          refine Finset.sum_congr rfl fun y_mid _ ↦ ?_
          rw [ih, governedCascadeChannel_def, InformationTheory.stateAwareChannel_apply,
            governedNodeChannel_def, InformationTheory.stateAwareChannel_apply]
      _ = (cascadeActionPMF D (fun i ↦ q i.castSucc) _ _ a' *
            governedActionPMF (q (Fin.last D)) (hq0 _) (hq1 _) b) *
          ∑ y_mid : Bool,
            finChainChannel D (fun i ↦ governedNodeActionChannels (ε₀ i.castSucc)
              (ε₁ i.castSucc) (h0 _) (h0' _) (h1 _) (h1' _) (a' i)) x y_mid *
            governedNodeActionChannels (ε₀ (Fin.last D)) (ε₁ (Fin.last D))
              (h0 _) (h0' _) (h1 _) (h1' _) b y_mid y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y_mid _ ↦ ?_
          ring
      _ = governedCascadeChannel (D + 1) ε₀ ε₁ q h0 h0' h1 h1' hq0 hq1 x (y, a) := by
          rw [governedCascadeChannel_def, InformationTheory.stateAwareChannel_apply]
          conv_rhs => rw [cascadeActionPMF_apply, Fin.prod_univ_castSucc, ← cascadeActionPMF_apply]
          simp only [a', b, finChainChannel_succ, channelComp_def, PMF.bind_apply, tsum_fintype]

/-- For a fixed action pattern `a`, the $D$-stage governed chain equals a single BSC with folded
crossover probability `cascadeBitXor D fun v ↦ if a v then ε₁ v else ε₀ v`. -/
lemma finChainChannel_governedAction {D : ℕ} (ε₀ ε₁ : Fin D → ℝ)
    (h0 : ∀ v, 0 ≤ ε₀ v) (h0' : ∀ v, ε₀ v ≤ 1)
    (h1 : ∀ v, 0 ≤ ε₁ v) (h1' : ∀ v, ε₁ v ≤ 1) (a : Fin D → Bool) :
    finChainChannel D (fun v ↦
      governedNodeActionChannels (ε₀ v) (ε₁ v) (h0 v) (h0' v) (h1 v) (h1' v) (a v)) =
    InformationTheory.binarySymmetricChannel
      (cascadeBitXor D fun v ↦ if a v then ε₁ v else ε₀ v)
      (cascadeBitXor_nonneg D _ (fun v ↦ by split_ifs <;> [exact h1 v; exact h0 v])
        (fun v ↦ by split_ifs <;> [exact h1' v; exact h0' v]))
      (cascadeBitXor_le_one D _ (fun v ↦ by split_ifs <;> [exact h1 v; exact h0 v])
        (fun v ↦ by split_ifs <;> [exact h1' v; exact h0' v])) := by
  have hfn : (fun v ↦ governedNodeActionChannels (ε₀ v) (ε₁ v)
      (h0 v) (h0' v) (h1 v) (h1' v) (a v)) =
      fun v ↦ InformationTheory.binarySymmetricChannel (if a v then ε₁ v else ε₀ v)
        (by split_ifs <;> [exact h1 v; exact h0 v])
        (by split_ifs <;> [exact h1' v; exact h0' v]) := by
    funext v; cases a v <;> simp [governedNodeActionChannels_def]
  rw [hfn]
  exact finChainChannel_binarySymmetricChannel D _ _ _

/-- **Exact Shannon capacity of the $D$-stage governed cascade**:
$C(P_{\mathrm{chain}}^{(q)}) = \sum_{a \in \{0,1\}^D} P_A(a)\bigl(1 - H_2(\star_v
\varepsilon_{v, a_v})\bigr)$. -/
theorem infoCapacity_governedCascadeChannel (D : ℕ) (ε₀ ε₁ q : Fin D → ℝ)
    (h0 : ∀ v, 0 ≤ ε₀ v) (h0' : ∀ v, ε₀ v ≤ 1)
    (h1 : ∀ v, 0 ≤ ε₁ v) (h1' : ∀ v, ε₁ v ≤ 1)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) :
    InformationTheory.infoCapacity
      (governedCascadeChannel D ε₀ ε₁ q h0 h0' h1 h1' hq0 hq1) =
    ∑ a : Fin D → Bool, (cascadeActionPMF D q hq0 hq1 a).toReal *
      (1 - Real.qaryEntropyBase 2 (cascadeBitXor D fun v ↦ if a v then ε₁ v else ε₀ v)) := by
  refine le_antisymm ?_ ?_
  · rw [governedCascadeChannel_def]
    refine (InformationTheory.infoCapacity_stateAwareChannel_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [finChainChannel_governedAction, InformationTheory.infoCapacity_binarySymmetricChannel]
  · have hle := InformationTheory.channelMutualInfo_le_infoCapacity
      (PMF.uniformFintype Bool) (governedCascadeChannel D ε₀ ε₁ q h0 h0' h1 h1' hq0 hq1)
    refine le_trans ?_ hle
    rw [governedCascadeChannel_def, InformationTheory.channelMutualInfo_stateAwareChannel]
    refine Finset.sum_le_sum fun a _ ↦ le_of_eq ?_
    rw [finChainChannel_governedAction,
      InformationTheory.channelMutualInfo_uniformFintype_binarySymmetricChannel]

/-- Marginalizing `cascadeActionPMF` over all stages other than `v` recovers the single-stage
`delegationRate`. -/
lemma sum_cascadeActionPMF_mul_stage {D : ℕ} (ε₀ ε₁ q : Fin D → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) (v : Fin D) :
    ∑ a : Fin D → Bool, (cascadeActionPMF D q hq0 hq1 a).toReal *
      (1 - Real.qaryEntropyBase 2 (if a v then ε₁ v else ε₀ v)) =
    delegationRate (ε₀ v) (ε₁ v) (q v) := by
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin D → Bool)) (fun a ↦ a v)
    (fun a ↦ (cascadeActionPMF D q hq0 hq1 a).toReal *
      (1 - Real.qaryEntropyBase 2 (if a v then ε₁ v else ε₀ v)))
  rw [← hfib]
  have hpart : ∀ b : Bool,
      ∑ a ∈ Finset.univ with a v = b, (cascadeActionPMF D q hq0 hq1 a).toReal *
        (1 - Real.qaryEntropyBase 2 (if a v then ε₁ v else ε₀ v)) =
      (governedActionPMF (q v) (hq0 v) (hq1 v) b).toReal *
        (1 - Real.qaryEntropyBase 2 (if b then ε₁ v else ε₀ v)) := by
    intro b
    have hcongr : ∑ a ∈ Finset.univ with a v = b, (cascadeActionPMF D q hq0 hq1 a).toReal *
        (1 - Real.qaryEntropyBase 2 (if a v then ε₁ v else ε₀ v)) =
        (∑ a ∈ Finset.univ with a v = b, (cascadeActionPMF D q hq0 hq1 a).toReal) *
          (1 - Real.qaryEntropyBase 2 (if b then ε₁ v else ε₀ v)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [(Finset.mem_filter.mp ha).2]
    rw [hcongr]
    congr 1
    have hmap := congrArg ENNReal.toReal (congrFun (congrArg DFunLike.coe
      (cascadeActionPMF_map_eval q hq0 hq1 v)) b)
    rw [PMF.map_apply, tsum_fintype] at hmap
    have hsum_filt :
        ∑ a ∈ Finset.univ with a v = b, cascadeActionPMF D q hq0 hq1 a =
          ∑ a : Fin D → Bool, @ite ENNReal (b = a v) (Classical.propDecidable _)
            (cascadeActionPMF D q hq0 hq1 a) 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> first | rfl | exact False.elim (by apply_assumption; symm; assumption)
    rw [← hsum_filt,
      ENNReal.toReal_sum fun a _ ↦ (cascadeActionPMF D q hq0 hq1).apply_ne_top a] at hmap
    exact hmap
  simp_rw [hpart, Fintype.sum_bool, governedActionPMF_apply]
  simp [ENNReal.toReal_ofReal (hq0 v), ENNReal.toReal_ofReal (sub_nonneg.mpr (hq1 v)),
    delegationRate_def]
  ring

/-- Single-stage Data Processing Inequality bound for `governedCascadeChannel`. -/
lemma infoCapacity_governedCascadeChannel_le_stage {D : ℕ} (ε₀ ε₁ q : Fin D → ℝ)
    (h0 : ∀ v, 0 ≤ ε₀ v) (h0' : ∀ v, ε₀ v ≤ 1)
    (h1 : ∀ v, 0 ≤ ε₁ v) (h1' : ∀ v, ε₁ v ≤ 1)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) (v : Fin D) :
    InformationTheory.infoCapacity (governedCascadeChannel D ε₀ ε₁ q h0 h0' h1 h1' hq0 hq1) ≤
      delegationRate (ε₀ v) (ε₁ v) (q v) := by
  rw [infoCapacity_governedCascadeChannel, ← sum_cascadeActionPMF_mul_stage ε₀ ε₁ q hq0 hq1 v]
  refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  let Wa : Fin D → InformationTheory.DiscreteChannel Bool Bool := fun w ↦
    governedNodeActionChannels (ε₀ w) (ε₁ w) (h0 w) (h0' w) (h1 w) (h1' w) (a w)
  obtain ⟨W_pre, W_post, hW⟩ := finChainChannel_eq_comp_stage D Wa v
  have hdpi := (infoCapacity_channelComp_le_right W_pre (channelComp (Wa v) W_post)).trans
    (infoCapacity_channelComp_le_left (Wa v) W_post)
  rw [← hW] at hdpi
  have hL : InformationTheory.infoCapacity (finChainChannel D Wa) =
      1 - Real.qaryEntropyBase 2 (cascadeBitXor D fun w ↦ if a w then ε₁ w else ε₀ w) := by
    dsimp [Wa]
    rw [finChainChannel_governedAction, InformationTheory.infoCapacity_binarySymmetricChannel]
  have hR : InformationTheory.infoCapacity (Wa v) =
      1 - Real.qaryEntropyBase 2 (if a v then ε₁ v else ε₀ v) := by
    dsimp [Wa]
    cases a v <;> simp [governedNodeActionChannels_def,
      InformationTheory.infoCapacity_binarySymmetricChannel]
  linarith [hdpi, hL, hR]

/-- **Theorem 1 (Cascade bottleneck upper bound)**: for any $D \ge 1$ governed delegation stages
with $0 \le \varepsilon_{v,1} \le \varepsilon_{v,0} \le 1/2$ and admissible review fractions
$0 \le q_v \le B_v \le 1$, the cascade capacity satisfies
$C(P_{\mathrm{chain}}^{(q)}) \le \min_v C_v(B_v)$. -/
theorem infoCapacity_governedCascadeChannel_le_min (D : ℕ) [NeZero D] (ε₀ ε₁ q B : Fin D → ℝ)
    (h1 : ∀ v, 0 ≤ ε₁ v) (h10 : ∀ v, ε₁ v ≤ ε₀ v) (h0 : ∀ v, ε₀ v ≤ 1 / 2)
    (hq0 : ∀ v, 0 ≤ q v) (hqB : ∀ v, q v ≤ B v) (hB1 : ∀ v, B v ≤ 1) :
    InformationTheory.infoCapacity
      (governedCascadeChannel D ε₀ ε₁ q (fun v ↦ (h1 v).trans (h10 v))
        (fun v ↦ (h0 v).trans (by norm_num)) h1 (fun v ↦ (h10 v).trans ((h0 v).trans
        (by norm_num))) hq0 (fun v ↦ (hqB v).trans (hB1 v))) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun v ↦ delegationCapacity (ε₀ v) (ε₁ v) (B v)) := by
  refine Finset.le_inf' Finset.univ_nonempty _ fun v _ ↦ ?_
  exact (infoCapacity_governedCascadeChannel_le_stage ε₀ ε₁ q _ _ _ _ _ _ v).trans
    (delegationRate_le_delegationCapacity (h1 v) (h10 v) (h0 v) (hqB v))

/-- Equivalent bottleneck bound for the sequential pipeline `seqGovernedCascadeChannel`. -/
theorem infoCapacity_seqGovernedCascadeChannel_le_min (D : ℕ) [NeZero D] (ε₀ ε₁ q B : Fin D → ℝ)
    (h1 : ∀ v, 0 ≤ ε₁ v) (h10 : ∀ v, ε₁ v ≤ ε₀ v) (h0 : ∀ v, ε₀ v ≤ 1 / 2)
    (hq0 : ∀ v, 0 ≤ q v) (hqB : ∀ v, q v ≤ B v) (hB1 : ∀ v, B v ≤ 1) :
    InformationTheory.infoCapacity
      (seqGovernedCascadeChannel D ε₀ ε₁ q (fun v ↦ (h1 v).trans (h10 v))
        (fun v ↦ (h0 v).trans (by norm_num)) h1 (fun v ↦ (h10 v).trans ((h0 v).trans
        (by norm_num))) hq0 (fun v ↦ (hqB v).trans (hB1 v))) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun v ↦ delegationCapacity (ε₀ v) (ε₁ v) (B v)) := by
  rw [seqGovernedCascadeChannel_eq_governedCascadeChannel]
  exact infoCapacity_governedCascadeChannel_le_min D ε₀ ε₁ q B h1 h10 h0 hq0 hqB hB1

end Papers.arxiv_2606_15563
end

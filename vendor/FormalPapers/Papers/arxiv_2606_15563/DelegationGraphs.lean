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

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2606_15563.ReturnOperator

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Delegation Graphs, Aggregation Rules, DAG Propagation, SDLC, and Diamond Fragility

Formalizes DAG uncertainty propagation, recursive chain ceiling, super-multiplicative masking,
governance-overhead duality, SDLC fan-out cascade, and diamond conditional fragility in
`arXiv:2606.15563v1` (Section 1 and Figure 1).

## Source correspondence (`paper_complete.tex`, `arXiv:2606.15563v1`)
- Eq. (7) (lines 404–432): `prodAggregation`, `minAggregation`,
  `weightedMeanAggregation`, `effectiveSkill`, `dagParentFinset`, `dagEffectiveSkillProd`,
  `dagEffectiveSkillMin`, `dagEffectiveSkillWeightedMean`,
  `dagEffectiveSkill_prod_le_min_le_weightedMean`, `dagRawQuality`, `dagCorrectedQuality`,
  `dagQuality_unique`, `dagQuality_mem_Icc`, `dagMaskingIndex`.
- Lines 399–403, 434–444, Figure 1 (lines 1156–1166): `sdlcDigraph`,
  `sdlc_merge_masking_gt_branch`, `sdlc_supermultiplicative_masking`,
  `sdlc_worked_example_masking`, `sdlc_fanout_cascade_drop`.
- Lines 435–438, 594, 887–891 (Table 1): `diamondDigraph`, `diamondJointPMF`,
  `diamond_fragility_ratio_gt_one`, `diamond_vs_independent_marginals`.
- Eq. (11) (lines 652–670) & lines 680–690: `chainCorrectedQuality`,
  `prodChainCeiling_le_chainCorrectedQuality`, `supermultiplicative_chain_masking`,
  `governanceOverhead_le_iff_le_operationalCeiling`.
-/

public section

noncomputable section

open scoped BigOperators
open Set

namespace Papers.arxiv_2606_15563

/-! ### Parent aggregation operators and effective skill -/

/-- Product aggregation $\prod_{u \in s} q(u)$ at a merge gate. -/
def prodAggregation {ι : Type*} (s : Finset ι) (q : ι → ℝ) : ℝ := ∏ u ∈ s, q u
lemma prodAggregation_def {ι : Type*} (s : Finset ι) (q : ι → ℝ) :
    prodAggregation s q = ∏ u ∈ s, q u := by rfl

/-- Weakest-link aggregation $\min_{u \in s} q(u)$ over a nonempty parent set $s$. -/
def minAggregation {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (q : ι → ℝ) : ℝ := s.inf' hs q
lemma minAggregation_def {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (q : ι → ℝ) :
    minAggregation s hs q = s.inf' hs q := by rfl

/-- Weighted-mean aggregation $\sum_{u \in s} w(u) q(u)$ across parent nodes. -/
def weightedMeanAggregation {ι : Type*} (s : Finset ι) (w q : ι → ℝ) : ℝ :=
  ∑ u ∈ s, w u * q u
lemma weightedMeanAggregation_def {ι : Type*} (s : Finset ι) (w q : ι → ℝ) :
    weightedMeanAggregation s w q = ∑ u ∈ s, w u * q u := by rfl

/-- Effective skill $\sigma_{\mathrm{skill,eff}}(v) = \sigma_{\mathrm{skill}}(v) \cdot
\mathrm{AGG}(\dots)$. -/
def effectiveSkill (σ_skill agg : ℝ) : ℝ := σ_skill * agg
lemma effectiveSkill_def (σ_skill agg : ℝ) : effectiveSkill σ_skill agg = σ_skill * agg := by rfl

/-- When parent qualities lie in $[0, 1]$ on nonempty $s$, $\prod_u q(u) \le \min_u q(u)$. -/
theorem prodAggregation_le_minAggregation {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (q : ι → ℝ) (hq : ∀ u ∈ s, q u ∈ Icc (0 : ℝ) 1) :
    prodAggregation s q ≤ minAggregation s hs q := by
  classical
  rw [minAggregation_def, Finset.le_inf'_iff]; intro u hu
  rw [prodAggregation_def, ← Finset.mul_prod_erase s q hu]
  exact mul_le_of_le_one_right (hq u hu).1 <| Finset.prod_le_one
    (fun v hv ↦ (hq v (Finset.mem_of_mem_erase hv)).1)
    (fun v hv ↦ (hq v (Finset.mem_of_mem_erase hv)).2)

/-- For nonnegative weights summing to $1$ on nonempty $s$, $\min_u q(u) \le \sum_u w(u) q(u)$. -/
theorem minAggregation_le_weightedMeanAggregation {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w q : ι → ℝ) (hw0 : ∀ u ∈ s, 0 ≤ w u) (hw1 : ∑ u ∈ s, w u = 1) :
    minAggregation s hs q ≤ weightedMeanAggregation s w q := by
  rw [minAggregation_def, weightedMeanAggregation_def]
  calc s.inf' hs q = (∑ u ∈ s, w u) * s.inf' hs q := by rw [hw1, one_mul]
    _ = ∑ u ∈ s, w u * s.inf' hs q := Finset.sum_mul s w _
    _ ≤ ∑ u ∈ s, w u * q u :=
      Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le q hu) (hw0 u hu)

/-- For $\sigma_{\mathrm{skill}} \ge 0$, product aggregation gives the smallest effective skill
among product, weakest-link, and weighted-mean aggregation. -/
theorem effectiveSkill_prod_le_min_le_weightedMean {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w q : ι → ℝ) {σ_skill : ℝ} (hσ : 0 ≤ σ_skill)
    (hq : ∀ u ∈ s, q u ∈ Icc (0 : ℝ) 1) (hw0 : ∀ u ∈ s, 0 ≤ w u) (hw1 : ∑ u ∈ s, w u = 1) :
    effectiveSkill σ_skill (prodAggregation s q) ≤
      effectiveSkill σ_skill (minAggregation s hs q) ∧
    effectiveSkill σ_skill (minAggregation s hs q) ≤
      effectiveSkill σ_skill (weightedMeanAggregation s w q) :=
  ⟨mul_le_mul_of_nonneg_left (prodAggregation_le_minAggregation s hs q hq) hσ,
    mul_le_mul_of_nonneg_left (minAggregation_le_weightedMeanAggregation s hs w q hw0 hw1) hσ⟩

/-! ### Recursive chain quality and super-multiplicative masking -/

/-- Single-layer corrected quality $\mathrm{correctedSupport}(R_0(\sigma_{\mathrm{skill}}
q_{\mathrm{prev}}), c)$. -/
def chainLayerCorrected (η δ σ_skill c q_prev : ℝ) : ℝ :=
  correctedSupport (returnFixedPointZero η δ (σ_skill * q_prev)) c
lemma chainLayerCorrected_def (η δ σ_skill c q_prev : ℝ) :
    chainLayerCorrected η δ σ_skill c q_prev =
      correctedSupport (returnFixedPointZero η δ (σ_skill * q_prev)) c := by rfl

/-- Recursive chain corrected quality $\sigma_{\mathrm{corr}}^*(i)$ starting from $1$. -/
def chainCorrectedQuality (η δ σ_skill c : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => chainLayerCorrected η δ σ_skill c (chainCorrectedQuality η δ σ_skill c i)
@[simp] theorem chainCorrectedQuality_zero (η δ σ_skill c : ℝ) :
    chainCorrectedQuality η δ σ_skill c 0 = 1 := by rfl
@[simp] theorem chainCorrectedQuality_succ (η δ σ_skill c : ℝ) (i : ℕ) :
    chainCorrectedQuality η δ σ_skill c (i + 1) =
      chainLayerCorrected η δ σ_skill c (chainCorrectedQuality η δ σ_skill c i) := by rfl

/-- Stationary raw support $\sigma_{\mathrm{raw}}^*(k) =
R_0(\sigma_{\mathrm{skill}} \cdot \sigma_{\mathrm{corr}}^*(k))$ at layer $k$. -/
def chainRawQuality (η δ σ_skill c : ℝ) (k : ℕ) : ℝ :=
  returnFixedPointZero η δ (σ_skill * chainCorrectedQuality η δ σ_skill c k)
lemma chainRawQuality_def (η δ σ_skill c : ℝ) (k : ℕ) :
    chainRawQuality η δ σ_skill c k =
      returnFixedPointZero η δ (σ_skill * chainCorrectedQuality η δ σ_skill c k) := by rfl

/-- Naive independent-layer ceiling $C_{\mathrm{prod}}(D) = [\sigma_{\mathrm{corr}}^*(1)]^D$. -/
def prodChainCeiling (η δ σ_skill c : ℝ) (D : ℕ) : ℝ :=
  (chainCorrectedQuality η δ σ_skill c 1) ^ D
lemma prodChainCeiling_def (η δ σ_skill c : ℝ) (D : ℕ) :
    prodChainCeiling η δ σ_skill c D = (chainCorrectedQuality η δ σ_skill c 1) ^ D := by rfl

/-- Every recursive chain quality $\sigma_{\mathrm{corr}}^*(i)$ lies in $[0, 1]$. -/
theorem chainCorrectedQuality_mem_Icc {η δ σ_skill c : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hsum : 0 < η + δ) (hskill : σ_skill ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (i : ℕ) :
    chainCorrectedQuality η δ σ_skill c i ∈ Icc (0 : ℝ) 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [chainCorrectedQuality_succ, chainLayerCorrected_def, ← returnFixedPoint_zero_eq]
    have hp : σ_skill * chainCorrectedQuality η δ σ_skill c i ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hskill.1 ih.1,
        (mul_le_mul_of_nonneg_left ih.2 hskill.1).trans (by simpa using hskill.2)⟩
    exact (correctedSupport_mem_Icc
      (returnFixedPoint_mem_Icc hη hδ hsum hp ⟨le_rfl, zero_le_one⟩) hc).1

/-- **Conservative product lower bound**: $C_{\mathrm{prod}}(D) \le C_{\mathrm{op}}(D)$. -/
theorem prodChainCeiling_le_chainCorrectedQuality {η δ σ_skill c : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hsum : 0 < η + δ) (hskill : σ_skill ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (D : ℕ) :
    prodChainCeiling η δ σ_skill c D ≤ chainCorrectedQuality η δ σ_skill c D := by
  rw [prodChainCeiling_def]
  have hstep : ∀ x ∈ Icc (0 : ℝ) 1,
      chainCorrectedQuality η δ σ_skill c 1 * x ≤ chainLayerCorrected η δ σ_skill c x := by
    intro x hx
    simp only [chainCorrectedQuality_succ, chainCorrectedQuality_zero, chainLayerCorrected_def,
      correctedSupport_def, returnFixedPointZero_def, mul_one]
    have hid : (η * σ_skill / (η + δ) + (1 - η * σ_skill / (η + δ)) * c) * x + c * (1 - x) =
        η * (σ_skill * x) / (η + δ) + (1 - η * (σ_skill * x) / (η + δ)) * c := by
      field_simp [hsum.ne']; ring
    linarith [mul_nonneg hc.1 (sub_nonneg.mpr hx.2)]
  induction D with
  | zero => simp
  | succ D ih =>
    rw [pow_succ', chainCorrectedQuality_succ]
    exact (mul_le_mul_of_nonneg_left ih
      (chainCorrectedQuality_mem_Icc hη hδ hsum hskill hc 1).1).trans
      (hstep _ (chainCorrectedQuality_mem_Icc hη hδ hsum hskill hc D))

/-- Layer-$k$ masking index $M^*(k) = \mathrm{maskingIndex}(\sigma_{\mathrm{raw}}^*(k), c)$. -/
def chainLayerMasking (η δ σ_skill c : ℝ) (k : ℕ) : ℝ :=
  maskingIndex (chainRawQuality η δ σ_skill c k) c
lemma chainLayerMasking_def (η δ σ_skill c : ℝ) (k : ℕ) :
    chainLayerMasking η δ σ_skill c k = maskingIndex (chainRawQuality η δ σ_skill c k) c := by rfl

/-- Total multiplicative masking index $M^*_{\mathrm{total}}(D) = \prod_{k < D} M^*(k)$. -/
def totalChainMasking (η δ σ_skill c : ℝ) (D : ℕ) : ℝ :=
  ∏ k ∈ Finset.range D, chainLayerMasking η δ σ_skill c k
lemma totalChainMasking_def (η δ σ_skill c : ℝ) (D : ℕ) :
    totalChainMasking η δ σ_skill c D =
      ∏ k ∈ Finset.range D, chainLayerMasking η δ σ_skill c k := by rfl

/-- When $\eta > 0, \delta \ge 0$ and $\sigma_{\mathrm{skill}}, c \in (0, 1)$,
`chainCorrectedQuality` strictly decreases with depth $i$. -/
theorem chainCorrectedQuality_strictAnti {η δ σ_skill c : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    (hskill0 : 0 < σ_skill) (hskill1 : σ_skill < 1) (hc1 : c < 1) (i : ℕ) :
    chainCorrectedQuality η δ σ_skill c (i + 1) < chainCorrectedQuality η δ σ_skill c i := by
  have hsum : 0 < η + δ := by linarith
  induction i with
  | zero =>
    rw [chainCorrectedQuality_succ, chainCorrectedQuality_zero, chainLayerCorrected_def,
      correctedSupport_def, returnFixedPointZero_def, mul_one]
    have hr : η * σ_skill / (η + δ) < 1 := (div_lt_one hsum).mpr (by nlinarith)
    linarith [mul_lt_of_lt_one_right (sub_pos.mpr hr) hc1]
  | succ i ih =>
    simp only [chainCorrectedQuality_succ, chainLayerCorrected_def, correctedSupport_def,
      returnFixedPointZero_def] at ih ⊢
    have hcoeff : 0 < (η * σ_skill / (η + δ)) * (1 - c) :=
      mul_pos (div_pos (mul_pos hη hskill0) hsum) (sub_pos.mpr hc1)
    have hid : ∀ x : ℝ, η * (σ_skill * x) / (η + δ) + (1 - η * (σ_skill * x) / (η + δ)) * c =
        c + ((η * σ_skill / (η + δ)) * (1 - c)) * x := fun x ↦ by field_simp [hsum.ne']; ring
    have hmul := mul_lt_mul_of_pos_left ih hcoeff
    simp_rw [hid] at hmul ⊢; linarith

/-- Under $\eta > 0, \delta \ge 0$ and $\sigma_{\mathrm{skill}}, c \in (0, 1)$,
`chainLayerMasking` strictly increases with $k$: $M^*(k) < M^*(k + 1)$. -/
theorem chainLayerMasking_strictMono {η δ σ_skill c : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    (hskill0 : 0 < σ_skill) (hskill1 : σ_skill < 1) (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) :
    chainLayerMasking η δ σ_skill c k < chainLayerMasking η δ σ_skill c (k + 1) := by
  have hsum : 0 < η + δ := by linarith
  have hm := chainCorrectedQuality_mem_Icc hη.le hδ hsum ⟨hskill0.le, hskill1.le⟩ ⟨hc0.le, hc1.le⟩ k
  have hq_pos : 0 < chainCorrectedQuality η δ σ_skill c (k + 1) := by
    rw [chainCorrectedQuality_succ, chainLayerCorrected_def, correctedSupport_def,
      returnFixedPointZero_def]
    linarith [mul_nonneg (div_nonneg (mul_nonneg hη.le (mul_nonneg hskill0.le hm.1)) hsum.le)
      (sub_nonneg.mpr hc1.le)]
  have hraw_pos : 0 < chainRawQuality η δ σ_skill c (k + 1) := by
    rw [chainRawQuality_def, returnFixedPointZero_def]
    exact div_pos (mul_pos hη (mul_pos hskill0 hq_pos)) hsum
  have hraw_lt : chainRawQuality η δ σ_skill c (k + 1) < chainRawQuality η δ σ_skill c k := by
    simp only [chainRawQuality_def, returnFixedPointZero_def]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
      (chainCorrectedQuality_strictAnti hη hδ hskill0 hskill1 hc1 k) hskill0) hη) hsum
  exact maskingIndex_strictAntiOn_raw hc0 hraw_pos hraw_lt

/-- **Super-multiplicative compounding**: for $D \ge 2$, $(M^*(0))^D < M^*_{\mathrm{total}}(D)$. -/
theorem supermultiplicative_chain_masking {η δ σ_skill c : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    (hskill0 : 0 < σ_skill) (hskill1 : σ_skill < 1) (hc0 : 0 < c) (hc1 : c < 1)
    {D : ℕ} (hD : 2 ≤ D) :
    (chainLayerMasking η δ σ_skill c 0) ^ D < totalChainMasking η δ σ_skill c D := by
  have hsum : 0 < η + δ := by linarith
  have hmono : StrictMono (chainLayerMasking η δ σ_skill c) :=
    strictMono_nat_of_lt_succ (chainLayerMasking_strictMono hη hδ hskill0 hskill1 hc0 hc1)
  have hm0_pos : 0 < chainLayerMasking η δ σ_skill c 0 := by
    rw [chainLayerMasking_def, chainRawQuality_def, chainCorrectedQuality_zero,
      returnFixedPointZero_def, maskingIndex_def, correctedSupport_def, mul_one]
    have hr0 : 0 < η * σ_skill / (η + δ) := div_pos (mul_pos hη hskill0) hsum
    have hr1 : η * σ_skill / (η + δ) < 1 := (div_lt_one hsum).mpr (by nlinarith)
    exact div_pos (by nlinarith) hr0
  rw [totalChainMasking_def]; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD
  induction k with
  | zero =>
    rw [add_zero, Finset.prod_range_succ, Finset.prod_range_one, sq]
    exact mul_lt_mul_of_pos_left (hmono zero_lt_one) hm0_pos
  | succ k ih =>
    rw [← add_assoc, pow_succ, Finset.prod_range_succ]
    exact mul_lt_mul'' (ih (by omega)) (hmono (by omega)) (pow_nonneg hm0_pos.le _) hm0_pos.le

/-! ### Governance overhead duality -/

/-- Minimum governance cost $R(p_{\min}) = \inf\{\mathrm{Cost}(\pi) \mid \mathrm{Qual}(\pi) \ge
p_{\min}\}$. -/
def governanceOverhead {Policy : Type*} (cost qual : Policy → ℝ) (p_min : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ π : Policy, p_min ≤ qual π ∧ cost π = r}
lemma governanceOverhead_def {Policy : Type*} (cost qual : Policy → ℝ) (p_min : ℝ) :
    governanceOverhead cost qual p_min =
      sInf {r : ℝ | ∃ π : Policy, p_min ≤ qual π ∧ cost π = r} := by rfl

/-- Operational quality ceiling $C_{\mathrm{op}}(B) = \sup\{\mathrm{Qual}(\pi) \mid
\mathrm{Cost}(\pi) \le B\}$. -/
def operationalCeiling {Policy : Type*} (cost qual : Policy → ℝ) (budget : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ π : Policy, cost π ≤ budget ∧ qual π = r}
lemma operationalCeiling_def {Policy : Type*} (cost qual : Policy → ℝ) (budget : ℝ) :
    operationalCeiling cost qual budget =
      sSup {r : ℝ | ∃ π : Policy, cost π ≤ budget ∧ qual π = r} := by rfl

/-- **Governance overhead / capacity duality** on any finite policy space. -/
theorem governanceOverhead_le_iff_le_operationalCeiling {Policy : Type*} [Finite Policy]
    (cost qual : Policy → ℝ) (p_min budget : ℝ)
    (hne_over : {r : ℝ | ∃ π : Policy, p_min ≤ qual π ∧ cost π = r}.Nonempty)
    (hne_ceil : {r : ℝ | ∃ π : Policy, cost π ≤ budget ∧ qual π = r}.Nonempty) :
    governanceOverhead cost qual p_min ≤ budget ↔ p_min ≤ operationalCeiling cost qual budget := by
  let S_over : Set ℝ := {r : ℝ | ∃ π : Policy, p_min ≤ qual π ∧ cost π = r}
  let S_ceil : Set ℝ := {r : ℝ | ∃ π : Policy, cost π ≤ budget ∧ qual π = r}
  have hfin_over : S_over.Finite := (Set.finite_range cost).subset fun r ⟨π, _, hπ⟩ ↦ ⟨π, hπ⟩
  have hfin_ceil : S_ceil.Finite := (Set.finite_range qual).subset fun r ⟨π, _, hπ⟩ ↦ ⟨π, hπ⟩
  constructor
  · intro hover; have hne := hfin_over.toFinset_nonempty.mpr hne_over
    obtain ⟨π, hq, hc⟩ := hfin_over.mem_toFinset.mp (Finset.min'_mem _ hne)
    have hmin : hfin_over.toFinset.min' hne ≤ sInf S_over :=
      le_csInf hne_over fun r hr ↦ Finset.min'_le _ r (hfin_over.mem_toFinset.mpr hr)
    exact hq.trans (le_csSup hfin_ceil.bddAbove ⟨π, hc ▸ (hmin.trans hover), rfl⟩)
  · intro hceil; have hne := hfin_ceil.toFinset_nonempty.mpr hne_ceil
    obtain ⟨π, hc, hq⟩ := hfin_ceil.mem_toFinset.mp (Finset.max'_mem _ hne)
    have hmax : sSup S_ceil ≤ hfin_ceil.toFinset.max' hne :=
      csSup_le hne_ceil fun r hr ↦ Finset.le_max' _ r (hfin_ceil.mem_toFinset.mpr hr)
    exact (csInf_le hfin_over.bddBelow ⟨π, hq ▸ (hceil.trans hmax), rfl⟩).trans hc

/-! ### Canonical DAG parent coupling and topological propagation -/

/-- Finite parent set $\{u \in V \mid D.\mathrm{Adj}\; u\; v\}$ of vertex $v$. -/
def dagParentFinset {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    Finset V := Finset.univ.filter fun u ↦ D.Adj u v
lemma dagParentFinset_def {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    dagParentFinset D v = Finset.univ.filter fun u ↦ D.Adj u v := by rfl
@[simp, grind =] theorem mem_dagParentFinset_iff {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] {u v : V} : u ∈ dagParentFinset D v ↔ D.Adj u v := by
  simp [dagParentFinset_def]
@[simp] theorem coe_dagParentFinset {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (v : V) : (dagParentFinset D v : Set V) = D.inNeighborSet v := by
  ext u; rw [Finset.mem_coe, mem_dagParentFinset_iff, Digraph.inNeighborSet_def, Set.mem_ofPred_eq]
theorem dagParentFinset_nonempty_iff {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (v : V) : (dagParentFinset D v).Nonempty ↔ ¬ D.IsSource v := by
  rw [Digraph.isSource_iff, Finset.Nonempty]; simp

/-- Effective skill $\sigma_{\mathrm{skill}}(v) \prod_{u \in \mathrm{pa}(v)} q(u)$ on $D$. -/
def dagEffectiveSkillProd {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (σ_skill q : V → ℝ) (v : V) : ℝ :=
  effectiveSkill (σ_skill v) (prodAggregation (dagParentFinset D v) q)
lemma dagEffectiveSkillProd_def {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (σ_skill q : V → ℝ) (v : V) : dagEffectiveSkillProd D σ_skill q v =
      effectiveSkill (σ_skill v) (prodAggregation (dagParentFinset D v) q) := by rfl

/-- Effective skill $\sigma_{\mathrm{skill}}(v) \min_{u \in \mathrm{pa}(v)} q(u)$ at $v$. -/
def dagEffectiveSkillMin {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (σ_skill q : V → ℝ) (v : V) (hv : ¬ D.IsSource v) : ℝ :=
  effectiveSkill (σ_skill v)
    (minAggregation (dagParentFinset D v) ((dagParentFinset_nonempty_iff D v).mpr hv) q)
lemma dagEffectiveSkillMin_def {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (σ_skill q : V → ℝ) (v : V) (hv : ¬ D.IsSource v) :
    dagEffectiveSkillMin D σ_skill q v hv = effectiveSkill (σ_skill v)
      (minAggregation (dagParentFinset D v) ((dagParentFinset_nonempty_iff D v).mpr hv) q) := by rfl

/-- Effective skill $\sigma_{\mathrm{skill}}(v) \sum_{u \in \mathrm{pa}(v)} w(v,u) q(u)$ on $D$. -/
def dagEffectiveSkillWeightedMean {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (σ_skill : V → ℝ) (w : V → V → ℝ) (q : V → ℝ) (v : V) : ℝ :=
  effectiveSkill (σ_skill v) (weightedMeanAggregation (dagParentFinset D v) (w v) q)
lemma dagEffectiveSkillWeightedMean_def {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (σ_skill : V → ℝ) (w : V → V → ℝ) (q : V → ℝ) (v : V) :
    dagEffectiveSkillWeightedMean D σ_skill w q v =
      effectiveSkill (σ_skill v) (weightedMeanAggregation (dagParentFinset D v) (w v) q) := by rfl

/-- At every non-source vertex $v$, product aggregation produces the smallest effective skill. -/
theorem dagEffectiveSkill_prod_le_min_le_weightedMean {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (σ_skill : V → ℝ) (w : V → V → ℝ) (q : V → ℝ) {v : V}
    (hv : ¬ D.IsSource v) (hσ : 0 ≤ σ_skill v) (hq : ∀ u, D.Adj u v → q u ∈ Icc (0 : ℝ) 1)
    (hw0 : ∀ u, D.Adj u v → 0 ≤ w v u) (hw1 : ∑ u ∈ dagParentFinset D v, w v u = 1) :
    dagEffectiveSkillProd D σ_skill q v ≤ dagEffectiveSkillMin D σ_skill q v hv ∧
      dagEffectiveSkillMin D σ_skill q v hv ≤ dagEffectiveSkillWeightedMean D σ_skill w q v :=
  effectiveSkill_prod_le_min_le_weightedMean (dagParentFinset D v)
    ((dagParentFinset_nonempty_iff D v).mpr hv) (w v) q hσ
    (fun u hu ↦ hq u ((mem_dagParentFinset_iff D).mp hu))
    (fun u hu ↦ hw0 u ((mem_dagParentFinset_iff D).mp hu)) hw1

/-- Adjacency in a finite acyclic digraph is well-founded (topological order witness). -/
lemma wellFounded_adj_of_isAcyclic {V : Type*} [Finite V] {D : Digraph V} (hacyc : D.IsAcyclic) :
    WellFounded D.Adj := by
  let _ : Fintype V := Fintype.ofFinite V
  have h := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  exact Subrelation.wf (fun huv ↦ h.choose_spec huv)
    (InvImage.wf (fun v ↦ (h.choose v).val) Nat.lt_wfRel.wf)

/-- Corrected quality $\sigma_{\mathrm{corr}}^*(v)$ propagated recursively along $D$. -/
def dagCorrectedQuality {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hacyc : D.IsAcyclic) (η δ : ℝ) (σ_skill c : V → ℝ) : V → ℝ :=
  (wellFounded_adj_of_isAcyclic hacyc).fix fun v rec ↦
    correctedSupport (returnFixedPointZero η δ (effectiveSkill (σ_skill v)
      (∏ u ∈ dagParentFinset D v, if h : D.Adj u v then rec u h else 1))) (c v)
lemma dagCorrectedQuality_def {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hacyc : D.IsAcyclic) (η δ : ℝ) (σ_skill c : V → ℝ) :
    dagCorrectedQuality D hacyc η δ σ_skill c =
      (wellFounded_adj_of_isAcyclic hacyc).fix fun v rec ↦
        correctedSupport (returnFixedPointZero η δ (effectiveSkill (σ_skill v)
          (∏ u ∈ dagParentFinset D v, if h : D.Adj u v then rec u h else 1))) (c v) := by rfl

/-- Stationary raw support $\sigma_{\mathrm{raw}}^*(v)$ on a finite acyclic digraph $D$. -/
def dagRawQuality {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hacyc : D.IsAcyclic) (η δ : ℝ) (σ_skill c : V → ℝ) (v : V) : ℝ :=
  returnFixedPointZero η δ
    (dagEffectiveSkillProd D σ_skill (dagCorrectedQuality D hacyc η δ σ_skill c) v)
lemma dagRawQuality_def {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hacyc : D.IsAcyclic) (η δ : ℝ) (σ_skill c : V → ℝ) (v : V) :
    dagRawQuality D hacyc η δ σ_skill c v = returnFixedPointZero η δ
      (dagEffectiveSkillProd D σ_skill (dagCorrectedQuality D hacyc η δ σ_skill c) v) := by rfl

/-- Topological fixed-point recurrence for `dagCorrectedQuality` at every vertex $v$. -/
theorem dagCorrectedQuality_eq {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hacyc : D.IsAcyclic) (η δ : ℝ) (σ_skill c : V → ℝ) (v : V) :
    dagCorrectedQuality D hacyc η δ σ_skill c v =
      correctedSupport (dagRawQuality D hacyc η δ σ_skill c v) (c v) := by
  rw [dagCorrectedQuality_def, WellFounded.fix_eq, dagRawQuality_def, dagEffectiveSkillProd_def,
    prodAggregation_def]
  exact congrArg
    (fun p ↦ correctedSupport (returnFixedPointZero η δ (effectiveSkill (σ_skill v) p)) (c v))
    (Finset.prod_congr rfl fun u hu ↦ (dif_pos ((mem_dagParentFinset_iff D).mp hu)).trans rfl)

/-- Uniqueness of the recursive DAG quality assignment on any finite acyclic digraph. -/
theorem dagQuality_unique {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hacyc : D.IsAcyclic) (η δ : ℝ) (σ_skill c q : V → ℝ)
    (hq : ∀ v, q v = correctedSupport
      (returnFixedPointZero η δ (dagEffectiveSkillProd D σ_skill q v)) (c v)) (v : V) :
    q v = dagCorrectedQuality D hacyc η δ σ_skill c v := by
  refine (wellFounded_adj_of_isAcyclic hacyc).induction
    (C := fun w ↦ q w = dagCorrectedQuality D hacyc η δ σ_skill c w) v fun v ih ↦ ?_
  rw [hq v, dagCorrectedQuality_eq, dagRawQuality_def, dagEffectiveSkillProd_def,
    dagEffectiveSkillProd_def, prodAggregation_def, prodAggregation_def]
  exact congrArg
    (fun p ↦ correctedSupport (returnFixedPointZero η δ (effectiveSkill (σ_skill v) p)) (c v))
    (Finset.prod_congr rfl fun u hu ↦ ih u ((mem_dagParentFinset_iff D).mp hu))

private lemma dagRaw_mem_Icc_of_parents {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hsum : 0 < η + δ)
    (σ_skill : V → ℝ) {q : V → ℝ} {v : V} (hskill : σ_skill v ∈ Icc (0 : ℝ) 1)
    (hq : ∀ u ∈ dagParentFinset D v, q u ∈ Icc (0 : ℝ) 1) :
    returnFixedPointZero η δ (dagEffectiveSkillProd D σ_skill q v) ∈ Icc (0 : ℝ) 1 := by
  have hp : prodAggregation (dagParentFinset D v) q ∈ Icc (0 : ℝ) 1 :=
    ⟨Finset.prod_nonneg fun u hu ↦ (hq u hu).1,
      Finset.prod_le_one (fun u hu ↦ (hq u hu).1) (fun u hu ↦ (hq u hu).2)⟩
  have he : dagEffectiveSkillProd D σ_skill q v ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hskill.1 hp.1,
      (mul_le_mul_of_nonneg_left hp.2 hskill.1).trans (by simpa using hskill.2)⟩
  rw [← returnFixedPoint_zero_eq]
  exact returnFixedPoint_mem_Icc hη hδ hsum he ⟨le_rfl, zero_le_one⟩

/-- All propagated raw and corrected vertex qualities remain in $[0, 1]$ on any finite DAG. -/
theorem dagQuality_mem_Icc {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hacyc : D.IsAcyclic) {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hsum : 0 < η + δ)
    {σ_skill c : V → ℝ} (hskill : ∀ v, σ_skill v ∈ Icc (0 : ℝ) 1)
    (hc : ∀ v, c v ∈ Icc (0 : ℝ) 1) (v : V) :
    dagRawQuality D hacyc η δ σ_skill c v ∈ Icc (0 : ℝ) 1 ∧
      dagCorrectedQuality D hacyc η δ σ_skill c v ∈ Icc (0 : ℝ) 1 := by
  have hcorr : ∀ w : V, dagCorrectedQuality D hacyc η δ σ_skill c w ∈ Icc (0 : ℝ) 1 := fun w ↦
    (wellFounded_adj_of_isAcyclic hacyc).induction
      (C := fun z ↦ dagCorrectedQuality D hacyc η δ σ_skill c z ∈ Icc (0 : ℝ) 1) w fun z ih ↦ by
      have hraw := dagRaw_mem_Icc_of_parents D hη hδ hsum σ_skill (hskill z)
        (fun u hu ↦ ih u ((mem_dagParentFinset_iff D).mp hu))
      rw [dagCorrectedQuality_eq]
      exact (correctedSupport_mem_Icc (by simpa [dagRawQuality_def] using hraw) (hc z)).1
  exact ⟨by simpa [dagRawQuality_def] using
    dagRaw_mem_Icc_of_parents D hη hδ hsum σ_skill (hskill v) (fun u _ ↦ hcorr u), hcorr v⟩

/-- Per-vertex masking index $M^*(v) = \sigma_{\mathrm{corr}}^*(v) / \sigma_{\mathrm{raw}}^*(v)$. -/
def dagMaskingIndex {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hacyc : D.IsAcyclic) (η δ : ℝ) (σ_skill c : V → ℝ) (v : V) : ℝ :=
  maskingIndex (dagRawQuality D hacyc η δ σ_skill c v) (c v)
lemma dagMaskingIndex_def {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hacyc : D.IsAcyclic) (η δ : ℝ) (σ_skill c : V → ℝ) (v : V) :
    dagMaskingIndex D hacyc η δ σ_skill c v =
      maskingIndex (dagRawQuality D hacyc η δ σ_skill c v) (c v) := by rfl

/-! ### SDLC delegation DAG (Figure 1A and Figure 1C) -/

/-- Six-node SDLC delegation digraph (Figure 1A): `0 → 1 → {2, 3, 4} → 5`. -/
def sdlcDigraph : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨ ((u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 5)
lemma sdlcDigraph_adj (u v : Fin 6) : sdlcDigraph.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨ ((u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 5) := by
  rfl
instance instDecidableRelSdlcDigraphAdj : DecidableRel sdlcDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨ ((u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 5)))
theorem sdlcDigraph_isAcyclic : sdlcDigraph.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 6), by decide⟩
theorem sdlcDigraph_isSource_zero : sdlcDigraph.IsSource 0 := by rw [Digraph.isSource_iff]; decide
theorem sdlcDigraph_isSink_five : sdlcDigraph.IsSink 5 := by rw [Digraph.isSink_iff]; decide
theorem sdlcDigraph_outDegree_one : sdlcDigraph.outDegree 1 = 3 := by
  rw [Digraph.outDegree_eq_card_filter]; decide
theorem sdlcDigraph_inDegree_five : sdlcDigraph.inDegree 5 = 3 := by
  rw [Digraph.inDegree_eq_card_filter]; decide

private lemma dagRaw_empty {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hacyc : D.IsAcyclic) (η δ : ℝ) (σ_skill c : V → ℝ) {v : V}
    (hpar : dagParentFinset D v = ∅) :
    dagRawQuality D hacyc η δ σ_skill c v = returnFixedPointZero η δ (σ_skill v) := by
  rw [dagRawQuality_def, dagEffectiveSkillProd_def, effectiveSkill_def, prodAggregation_def, hpar,
    Finset.prod_empty, mul_one]

private lemma dagRaw_singleton {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hacyc : D.IsAcyclic) (η δ : ℝ) (σ_skill c : V → ℝ) {u v : V}
    (hpar : dagParentFinset D v = {u}) :
    dagRawQuality D hacyc η δ σ_skill c v =
      returnFixedPointZero η δ (σ_skill v * dagCorrectedQuality D hacyc η δ σ_skill c u) := by
  rw [dagRawQuality_def, dagEffectiveSkillProd_def, effectiveSkill_def, prodAggregation_def, hpar,
    Finset.prod_singleton]

private lemma sdlc_uniform_qualities {η δ σ_skill c : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    (hskill0 : 0 < σ_skill) (hskill1 : σ_skill < 1) (hc0 : 0 < c) (hc1 : c < 1) :
    let r := dagRawQuality sdlcDigraph sdlcDigraph_isAcyclic η δ (fun _ ↦ σ_skill) (fun _ ↦ c)
    0 < r 5 ∧ r 5 < r 2 ∧ r 2 = r 3 ∧ r 3 = r 4 ∧ r 2 < r 1 ∧ r 1 < r 0 := by
  intro r; have hsum : 0 < η + δ := by linarith
  have hstep : ∀ {u v : Fin 6} {k : ℕ}, dagParentFinset sdlcDigraph v = {u} →
      r u = chainRawQuality η δ σ_skill c k → r v = chainRawQuality η δ σ_skill c (k + 1) := by
    intro u v k hpar hu; change dagRawQuality _ _ _ _ _ _ v = _
    change dagRawQuality _ _ _ _ _ _ u = _ at hu
    rw [dagRaw_singleton _ _ _ _ _ _ hpar, dagCorrectedQuality_eq, hu]; rfl
  have hr0 : r 0 = chainRawQuality η δ σ_skill c 0 := by
    change dagRawQuality _ _ _ _ _ _ 0 = _
    rw [dagRaw_empty _ _ _ _ _ _ (by decide : dagParentFinset sdlcDigraph 0 = ∅),
      chainRawQuality_def, chainCorrectedQuality_zero, mul_one]
  have hr1 := hstep (by decide : dagParentFinset sdlcDigraph 1 = {0}) hr0
  have hr2 := hstep (by decide : dagParentFinset sdlcDigraph 2 = {1}) hr1
  have hr3 := hstep (by decide : dagParentFinset sdlcDigraph 3 = {1}) hr1
  have hr4 := hstep (by decide : dagParentFinset sdlcDigraph 4 = {1}) hr1
  have hstrict : ∀ k, chainRawQuality η δ σ_skill c (k + 1) < chainRawQuality η δ σ_skill c k :=
    fun k ↦ by
      simp only [chainRawQuality_def, returnFixedPointZero_def]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
        (chainCorrectedQuality_strictAnti hη hδ hskill0 hskill1 hc1 k) hskill0) hη) hsum
  have hq_eq : ∀ {v : Fin 6}, r v = chainRawQuality η δ σ_skill c 2 →
      dagCorrectedQuality sdlcDigraph sdlcDigraph_isAcyclic η δ (fun _ ↦ σ_skill)
        (fun _ ↦ c) v = chainCorrectedQuality η δ σ_skill c 3 := fun hv ↦ by
    rw [dagCorrectedQuality_eq]; exact congrArg (correctedSupport · c) hv
  have hq2_pos : 0 < chainCorrectedQuality η δ σ_skill c 3 := by
    rw [← hq_eq hr2, dagCorrectedQuality_eq, correctedSupport_def]
    have hrm := (dagQuality_mem_Icc sdlcDigraph sdlcDigraph_isAcyclic hη.le hδ hsum
      (fun _ ↦ ⟨hskill0.le, hskill1.le⟩) (fun _ ↦ ⟨hc0.le, hc1.le⟩) 2).1
    linarith [mul_nonneg hrm.1 (sub_nonneg.mpr hc1.le)]
  have hq2_lt1 : chainCorrectedQuality η δ σ_skill c 3 < 1 :=
    (chainCorrectedQuality_strictAnti hη hδ hskill0 hskill1 hc1 2).trans
      ((chainCorrectedQuality_strictAnti hη hδ hskill0 hskill1 hc1 1).trans
        (by simpa using chainCorrectedQuality_strictAnti hη hδ hskill0 hskill1 hc1 0))
  have hr5_eq : r 5 = returnFixedPointZero η δ
      (σ_skill * (chainCorrectedQuality η δ σ_skill c 3 ^ 3)) := by
    change dagRawQuality _ _ _ _ _ _ 5 = _
    rw [dagRawQuality_def, dagEffectiveSkillProd_def, effectiveSkill_def, prodAggregation_def,
      (by decide : dagParentFinset sdlcDigraph 5 = {2, 3, 4}), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, hq_eq hr2, hq_eq hr3, hq_eq hr4,
      pow_three]
  refine ⟨?_, ?_, hr2.trans hr3.symm, hr3.trans hr4.symm,
    by rw [hr2, hr1]; exact hstrict 1, by rw [hr1, hr0]; exact hstrict 0⟩
  · rw [hr5_eq, returnFixedPointZero_def]
    exact div_pos (mul_pos hη (mul_pos hskill0 (pow_pos hq2_pos 3))) hsum
  · have hq_cub :
        chainCorrectedQuality η δ σ_skill c 3 ^ 3 < chainCorrectedQuality η δ σ_skill c 2 :=
      (by rw [pow_three]; nlinarith : chainCorrectedQuality η δ σ_skill c 3 ^ 3 <
        chainCorrectedQuality η δ σ_skill c 3).trans
        (chainCorrectedQuality_strictAnti hη hδ hskill0 hskill1 hc1 2)
    rw [hr5_eq, hr2, chainRawQuality_def, returnFixedPointZero_def, returnFixedPointZero_def]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hq_cub hskill0) hη) hsum

/-- **SDLC merge-gate masking amplification (Figure 1A)**: under product aggregation at node `5`,
masking strictly increases along every stage and is highest at the merge gate `5`. -/
theorem sdlc_merge_masking_gt_branch {η δ σ_skill c : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    (hskill0 : 0 < σ_skill) (hskill1 : σ_skill < 1) (hc0 : 0 < c) (hc1 : c < 1) :
    let m := dagMaskingIndex sdlcDigraph sdlcDigraph_isAcyclic η δ (fun _ ↦ σ_skill) (fun _ ↦ c)
    1 < m 0 ∧ m 0 < m 1 ∧ m 1 < m 2 ∧ m 2 = m 3 ∧ m 3 = m 4 ∧ m 2 < m 5 := by
  have hsum : 0 < η + δ := by linarith
  have hq := sdlc_uniform_qualities hη hδ hskill0 hskill1 hc0 hc1
  have hr0_lt : dagRawQuality sdlcDigraph sdlcDigraph_isAcyclic η δ
      (fun _ ↦ σ_skill) (fun _ ↦ c) 0 < 1 := by
    rw [dagRaw_empty _ _ _ _ _ _ (by decide), returnFixedPointZero_def, div_lt_one hsum]; nlinarith
  have hm0 : 1 < dagMaskingIndex sdlcDigraph sdlcDigraph_isAcyclic η δ
      (fun _ ↦ σ_skill) (fun _ ↦ c) 0 := by
    rw [dagMaskingIndex_def, one_lt_maskingIndex_iff
      (by linarith [hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2]) hr0_lt.le]
    exact ⟨hr0_lt, hc0⟩
  exact ⟨hm0, maskingIndex_strictAntiOn_raw hc0 (by linarith [hq.1, hq.2.1, hq.2.2.2.2.1])
      hq.2.2.2.2.2,
    maskingIndex_strictAntiOn_raw hc0 (by linarith [hq.1, hq.2.1]) hq.2.2.2.2.1,
    by simp [dagMaskingIndex_def, hq.2.2.1], by simp [dagMaskingIndex_def, hq.2.2.2.1],
    maskingIndex_strictAntiOn_raw hc0 hq.1 hq.2.1⟩

/-- **SDLC super-multiplicative compounding**: total masking along `0 → 1 → 2 → 5` exceeds
$(M^*(0))^4$. -/
theorem sdlc_supermultiplicative_masking {η δ σ_skill c : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    (hskill0 : 0 < σ_skill) (hskill1 : σ_skill < 1) (hc0 : 0 < c) (hc1 : c < 1) :
    let m := dagMaskingIndex sdlcDigraph sdlcDigraph_isAcyclic η δ (fun _ ↦ σ_skill) (fun _ ↦ c)
    (m 0) ^ 4 < m 0 * m 1 * m 2 * m 5 := by
  intro m; have hm := sdlc_merge_masking_gt_branch hη hδ hskill0 hskill1 hc0 hc1; dsimp only at hm
  have h0 : 0 < m 0 := by linarith [hm.1]
  have h1 : 0 < m 1 := h0.trans hm.2.1
  have h2 : 0 < m 2 := h1.trans hm.2.2.1
  rw [show m 0 ^ 4 = m 0 * m 0 * m 0 * m 0 by ring]
  exact mul_lt_mul' (mul_lt_mul' (mul_lt_mul_of_pos_left hm.2.1 h0).le (hm.2.1.trans hm.2.2.1)
    h0.le (mul_pos h0 h1)).le (hm.2.1.trans (hm.2.2.1.trans hm.2.2.2.2.2)) h0.le
    (mul_pos (mul_pos h0 h1) h2)

/-- Worked SDLC numerical check at $\sigma_{\mathrm{skill}} = 11/20, c = 13/20, \eta = 10,
\delta = 2$: $M^*(0) = 389/220$ and strict masking compounding holds through `5`. -/
theorem sdlc_worked_example_masking :
    let m := dagMaskingIndex sdlcDigraph sdlcDigraph_isAcyclic 10 2
      (fun _ ↦ (11 / 20 : ℝ)) (fun _ ↦ (13 / 20 : ℝ))
    m 0 = 389 / 220 ∧ 1 < m 0 ∧ m 0 < m 1 ∧ m 1 < m 2 ∧ m 2 < m 5 ∧
      (m 0) ^ 4 < m 0 * m 1 * m 2 * m 5 := by
  have hm := sdlc_merge_masking_gt_branch (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 11 / 20) (by norm_num) (by norm_num : (0 : ℝ) < 13 / 20) (by norm_num)
  have hsup := sdlc_supermultiplicative_masking (by norm_num : (0 : ℝ) < 10)
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 11 / 20) (by norm_num)
    (by norm_num : (0 : ℝ) < 13 / 20) (by norm_num)
  have hm0 : dagMaskingIndex sdlcDigraph sdlcDigraph_isAcyclic 10 2
      (fun _ ↦ (11 / 20 : ℝ)) (fun _ ↦ (13 / 20 : ℝ)) 0 = 389 / 220 := by
    rw [dagMaskingIndex_def, maskingIndex_def, correctedSupport_def,
      dagRaw_empty _ _ _ _ _ _ (by decide), returnFixedPointZero_def]; norm_num
  exact ⟨hm0, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.2, hsup⟩

private lemma sdlc_child_drop {η δ : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ) {σ_skill c_with : Fin 6 → ℝ}
    (hskill : ∀ v, σ_skill v ∈ Ioo (0 : ℝ) 1) (hc : ∀ v, c_with v ∈ Ioo (0 : ℝ) 1)
    (hq1 : dagCorrectedQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill
        (Function.update c_with 1 0) 1 <
      dagCorrectedQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill c_with 1)
    (hq1_pos : 0 < dagCorrectedQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill
        (Function.update c_with 1 0) 1)
    {v : Fin 6} (hpar : dagParentFinset sdlcDigraph v = {1}) (hv1 : v ≠ 1) :
    let c_no := Function.update c_with 1 0
    dagRawQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill c_no v <
      dagRawQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill c_with v ∧
    dagCorrectedQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill c_no v <
      dagCorrectedQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill c_with v ∧
    0 < dagCorrectedQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill c_no v := by
  intro c_no; have hsum : 0 < η + δ := by linarith
  have hrv : dagRawQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill c_no v <
      dagRawQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill c_with v := by
    simp only [dagRaw_singleton _ _ _ _ _ _ hpar, returnFixedPointZero_def]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hq1
      (hskill v).1) hη) hsum
  have hcv : c_no v = c_with v := by simp [c_no, hv1]
  have hqv : dagCorrectedQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill c_no v <
      dagCorrectedQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill c_with v := by
    rw [dagCorrectedQuality_eq, dagCorrectedQuality_eq, hcv, correctedSupport_def,
      correctedSupport_def]
    linarith [mul_pos (sub_pos.mpr hrv) (sub_pos.mpr (hc v).2)]
  have hrv_pos : 0 < dagRawQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill c_no v := by
    rw [dagRaw_singleton _ _ _ _ _ _ hpar, returnFixedPointZero_def]
    exact div_pos (mul_pos hη (mul_pos (hskill v).1 hq1_pos)) hsum
  refine ⟨hrv, hqv, ?_⟩; rw [dagCorrectedQuality_eq, hcv, correctedSupport_def]
  linarith [mul_nonneg hrv_pos.le (sub_nonneg.mpr (hc v).2.le), (hc v).1]

/-- **SDLC fan-out cascade (Figure 1C)**: removing the reviewer corrector (`c 1` drops to `0`)
leaves raw competence unchanged at `0` and `1`, strictly decreases corrected quality at `1`, and
strictly decreases both raw and corrected qualities across `{2, 3, 4, 5}`. -/
theorem sdlc_fanout_cascade_drop {η δ : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    {σ_skill c_with : Fin 6 → ℝ} (hskill : ∀ v, σ_skill v ∈ Ioo (0 : ℝ) 1)
    (hc : ∀ v, c_with v ∈ Ioo (0 : ℝ) 1) :
    let c_no := Function.update c_with 1 0
    let r_with := dagRawQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill c_with
    let q_with := dagCorrectedQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill c_with
    let r_no := dagRawQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill c_no
    let q_no := dagCorrectedQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill c_no
    r_no 0 = r_with 0 ∧ q_no 0 = q_with 0 ∧ r_no 1 = r_with 1 ∧ q_no 1 < q_with 1 ∧
      ∀ v ∈ ({2, 3, 4, 5} : Finset (Fin 6)), r_no v < r_with v ∧ q_no v < q_with v := by
  intro c_no r_with q_with r_no q_no; have hsum : 0 < η + δ := by linarith
  have hr0 : r_no 0 = r_with 0 := by
    change dagRawQuality _ _ _ _ _ _ 0 = dagRawQuality _ _ _ _ _ _ 0
    rw [dagRaw_empty _ _ _ _ _ _ (by decide), dagRaw_empty _ _ _ _ _ _ (by decide)]
  have hq0 : q_no 0 = q_with 0 := by
    change dagCorrectedQuality _ _ _ _ _ _ 0 = dagCorrectedQuality _ _ _ _ _ _ 0
    rw [dagCorrectedQuality_eq, dagCorrectedQuality_eq, show c_no 0 = c_with 0 by simp [c_no]]
    exact congrArg (correctedSupport · _) hr0
  have hr1 : r_no 1 = r_with 1 := by
    change dagRawQuality _ _ _ _ _ _ 1 = dagRawQuality _ _ _ _ _ _ 1
    rw [dagRaw_singleton _ _ _ _ _ _ (by decide : dagParentFinset sdlcDigraph 1 = {0}),
      dagRaw_singleton _ _ _ _ _ _ (by decide : dagParentFinset sdlcDigraph 1 = {0})]
    exact congrArg (returnFixedPointZero η δ ∘ (σ_skill 1 * ·)) hq0
  have hr1_lt : r_with 1 < 1 := by
    have hq0m := (dagQuality_mem_Icc sdlcDigraph sdlcDigraph_isAcyclic hη.le hδ hsum
      (fun u ↦ ⟨(hskill u).1.le, (hskill u).2.le⟩) (fun u ↦ ⟨(hc u).1.le, (hc u).2.le⟩) 0).2
    have hm_lt : σ_skill 1 * q_with 0 < 1 := by
      nlinarith [(hskill 1).1, (hskill 1).2, hq0m.1, hq0m.2]
    change dagRawQuality _ _ _ _ _ _ 1 < 1
    rw [dagRaw_singleton _ _ _ _ _ _ (by decide : dagParentFinset sdlcDigraph 1 = {0}),
      returnFixedPointZero_def, div_lt_one hsum]
    nlinarith [hη, hδ, hm_lt]
  have hq1_lt : q_no 1 < q_with 1 := by
    change dagCorrectedQuality _ _ _ _ _ _ 1 < dagCorrectedQuality _ _ _ _ _ _ 1
    rw [dagCorrectedQuality_eq, dagCorrectedQuality_eq, show c_no 1 = 0 by simp [c_no],
      show dagRawQuality sdlcDigraph sdlcDigraph_isAcyclic η δ σ_skill c_no 1 = r_with 1 from hr1,
      correctedSupport_def, correctedSupport_def]; linarith [mul_pos (sub_pos.mpr hr1_lt) (hc 1).1]
  have hq1_pos : 0 < q_no 1 := by
    have hr0_pos : 0 < r_no 0 := by
      change 0 < dagRawQuality _ _ _ _ _ _ 0
      rw [dagRaw_empty _ _ _ _ _ _ (by decide), returnFixedPointZero_def]
      exact div_pos (mul_pos hη (hskill 0).1) hsum
    have hq0_pos : 0 < q_no 0 := by
      change 0 < dagCorrectedQuality _ _ _ _ _ _ 0
      rw [dagCorrectedQuality_eq, correctedSupport_def, show c_no 0 = c_with 0 by simp [c_no]]
      linarith [mul_nonneg hr0_pos.le (sub_nonneg.mpr (hc 0).2.le), (hc 0).1]
    change 0 < dagCorrectedQuality _ _ _ _ _ _ 1
    rw [dagCorrectedQuality_eq, correctedSupport_def, show c_no 1 = 0 by simp [c_no], mul_zero,
      add_zero, dagRaw_singleton _ _ _ _ _ _ (by decide : dagParentFinset sdlcDigraph 1 = {0}),
      returnFixedPointZero_def]
    exact div_pos (mul_pos hη (mul_pos (hskill 1).1 hq0_pos)) hsum
  have h2 := sdlc_child_drop hη hδ hskill hc hq1_lt hq1_pos
    (by decide : dagParentFinset sdlcDigraph 2 = {1}) (by decide)
  have h3 := sdlc_child_drop hη hδ hskill hc hq1_lt hq1_pos
    (by decide : dagParentFinset sdlcDigraph 3 = {1}) (by decide)
  have h4 := sdlc_child_drop hη hδ hskill hc hq1_lt hq1_pos
    (by decide : dagParentFinset sdlcDigraph 4 = {1}) (by decide)
  have h5 : r_no 5 < r_with 5 ∧ q_no 5 < q_with 5 := by
    have hprod5 : ∏ u ∈ dagParentFinset sdlcDigraph 5, q_no u <
        ∏ u ∈ dagParentFinset sdlcDigraph 5, q_with u := by
      rw [(by decide : dagParentFinset sdlcDigraph 5 = {2, 3, 4}), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      exact mul_lt_mul' h2.2.1.le (mul_lt_mul' h3.2.1.le h4.2.1 h4.2.2.le (h3.2.2.trans h3.2.1))
        (mul_pos h3.2.2 h4.2.2).le (h2.2.2.trans h2.2.1)
    have hr5 : r_no 5 < r_with 5 := by
      simp only [r_no, r_with, dagRawQuality_def, dagEffectiveSkillProd_def, effectiveSkill_def,
        prodAggregation_def, returnFixedPointZero_def]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_left hprod5 (hskill 5).1) hη) hsum
    have hq5 : q_no 5 < q_with 5 := by
      change dagCorrectedQuality _ _ _ _ _ _ 5 < dagCorrectedQuality _ _ _ _ _ _ 5
      rw [dagCorrectedQuality_eq, dagCorrectedQuality_eq, show c_no 5 = c_with 5 by simp [c_no],
        correctedSupport_def, correctedSupport_def]
      linarith [mul_pos (sub_pos.mpr hr5) (sub_pos.mpr (hc 5).2)]
    exact ⟨hr5, hq5⟩
  refine ⟨hr0, hq0, hr1, hq1_lt, fun v hv ↦ ?_⟩
  rcases (by simpa using hv : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) with rfl | rfl | rfl | rfl
  · exact ⟨h2.1, h2.2.1⟩
  · exact ⟨h3.1, h3.2.1⟩
  · exact ⟨h4.1, h4.2.1⟩
  · exact h5

/-! ### Diamond motif and correlated-parent conditional fragility -/

/-- Four-node diamond delegation digraph (`0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`). -/
def diamondDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)
lemma diamondDigraph_adj (u v : Fin 4) :
    diamondDigraph.Adj u v ↔ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3) := by rfl
instance instDecidableRelDiamondDigraphAdj : DecidableRel diamondDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)))
theorem diamondDigraph_isAcyclic : diamondDigraph.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 4), by decide⟩
theorem diamondDigraph_isSource_zero : diamondDigraph.IsSource 0 := by
  rw [Digraph.isSource_iff]; decide
theorem diamondDigraph_isSink_three : diamondDigraph.IsSink 3 := by
  rw [Digraph.isSink_iff]; decide

/-- Bernoulli($p$) probability mass function on `Bool` (`true` with probability $p$). -/
def bernPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p))
    (by simp [← ENNReal.ofReal_add, hp0, sub_nonneg.mpr hp1])
lemma bernPMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernPMF p hp0 hp1 = PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p))
      (by simp [← ENNReal.ofReal_add, hp0, sub_nonneg.mpr hp1]) := by rfl
@[simp, grind =] theorem bernPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernPMF p hp0 hp1 b = ENNReal.ofReal (if b then p else 1 - p) := by rfl

/-- Exact joint distribution on $(A, B, C) \in \mathbb{B}^3$ in a diamond DAG where
$A \sim \mathrm{Bern}(q_A)$, $B = A \land B_{\mathrm{ind}}$, and $C = A \land C_{\mathrm{ind}}$. -/
def diamondJointPMF (qA rB rC : ℝ) (hqA0 : 0 ≤ qA) (hqA1 : qA ≤ 1)
    (hrB0 : 0 ≤ rB) (hrB1 : rB ≤ 1) (hrC0 : 0 ≤ rC) (hrC1 : rC ≤ 1) :
    PMF (Bool × Bool × Bool) :=
  (bernPMF qA hqA0 hqA1).bind fun a ↦
    (bernPMF rB hrB0 hrB1).bind fun b0 ↦
      (bernPMF rC hrC0 hrC1).map fun c0 ↦ (a, a && b0, a && c0)
lemma diamondJointPMF_def (qA rB rC : ℝ) (hqA0 : 0 ≤ qA) (hqA1 : qA ≤ 1)
    (hrB0 : 0 ≤ rB) (hrB1 : rB ≤ 1) (hrC0 : 0 ≤ rC) (hrC1 : rC ≤ 1) :
    diamondJointPMF qA rB rC hqA0 hqA1 hrB0 hrB1 hrC0 hrC1 =
      (bernPMF qA hqA0 hqA1).bind fun a ↦
        (bernPMF rB hrB0 hrB1).bind fun b0 ↦
          (bernPMF rC hrC0 hrC1).map fun c0 ↦ (a, a && b0, a && c0) := by rfl

/-- Event probability under `diamondJointPMF` for a Boolean predicate on $(A, B, C)$. -/
def diamondEventProb (μ : PMF (Bool × Bool × Bool)) (E : Bool × Bool × Bool → Bool) : ℝ :=
  ∑ x : Bool × Bool × Bool, if E x then (μ x).toReal else 0
lemma diamondEventProb_def (μ : PMF (Bool × Bool × Bool)) (E : Bool × Bool × Bool → Bool) :
    diamondEventProb μ E = ∑ x : Bool × Bool × Bool, if E x then (μ x).toReal else 0 := by rfl

private lemma toReal_diamondJointPMF_apply (qA rB rC : ℝ) (hqA0 : 0 ≤ qA) (hqA1 : qA ≤ 1)
    (hrB0 : 0 ≤ rB) (hrB1 : rB ≤ 1) (hrC0 : 0 ≤ rC) (hrC1 : rC ≤ 1) (a b c : Bool) :
    (diamondJointPMF qA rB rC hqA0 hqA1 hrB0 hrB1 hrC0 hrC1 (a, b, c)).toReal =
      if a then qA * (if b then rB else 1 - rB) * (if c then rC else 1 - rC)
      else if !b && !c then 1 - qA else 0 := by
  have h1q : 0 ≤ 1 - qA := sub_nonneg.mpr hqA1
  have h1rB : 0 ≤ 1 - rB := sub_nonneg.mpr hrB1; have h1rC : 0 ≤ 1 - rC := sub_nonneg.mpr hrC1
  have hrB_sum : ENNReal.ofReal rB + ENNReal.ofReal (1 - rB) = 1 := by
    rw [← ENNReal.ofReal_add hrB0 h1rB, add_sub_cancel, ENNReal.ofReal_one]
  have hrC_sum : ENNReal.ofReal rC + ENNReal.ofReal (1 - rC) = 1 := by
    rw [← ENNReal.ofReal_add hrC0 h1rC, add_sub_cancel, ENNReal.ofReal_one]
  rw [diamondJointPMF_def, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.bind_apply, PMF.map_apply, bernPMF_apply, tsum_fintype, Fintype.sum_bool]
  cases a <;> cases b <;> cases c <;>
    simp only [Bool.false_and, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
      Prod.mk.injEq, and_self, and_false, and_true, Bool.not_false, Bool.not_true,
      Bool.and_self, Bool.and_false, mul_zero, add_zero, zero_add, mul_one, ENNReal.toReal_zero,
      hrB_sum, hrC_sum] <;>
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal, hqA0, h1q, hrB0, h1rB, hrC0, h1rC, mul_assoc]

/-- Marginal success probability of branch $B$ is $\mathbb{P}(B = 1) = q_A r_B$. -/
theorem diamondJointPMF_marginal_B (qA rB rC : ℝ) (hqA0 : 0 ≤ qA) (hqA1 : qA ≤ 1)
    (hrB0 : 0 ≤ rB) (hrB1 : rB ≤ 1) (hrC0 : 0 ≤ rC) (hrC1 : rC ≤ 1) :
    diamondEventProb (diamondJointPMF qA rB rC hqA0 hqA1 hrB0 hrB1 hrC0 hrC1)
      (fun x ↦ x.2.1) = qA * rB := by
  simp [diamondEventProb_def, Fintype.sum_prod_type, toReal_diamondJointPMF_apply]; ring

/-- Marginal success probability of branch $C$ is $\mathbb{P}(C = 1) = q_A r_C$. -/
theorem diamondJointPMF_marginal_C (qA rB rC : ℝ) (hqA0 : 0 ≤ qA) (hqA1 : qA ≤ 1)
    (hrB0 : 0 ≤ rB) (hrB1 : rB ≤ 1) (hrC0 : 0 ≤ rC) (hrC1 : rC ≤ 1) :
    diamondEventProb (diamondJointPMF qA rB rC hqA0 hqA1 hrB0 hrB1 hrC0 hrC1)
      (fun x ↦ x.2.2) = qA * rC := by
  simp [diamondEventProb_def, Fintype.sum_prod_type, toReal_diamondJointPMF_apply]; ring

/-- Unconditional merge success probability is $\mathbb{P}(D = 1) = q_A r_B r_C$. -/
theorem diamond_unconditional_success_prob (qA rB rC : ℝ) (hqA0 : 0 ≤ qA) (hqA1 : qA ≤ 1)
    (hrB0 : 0 ≤ rB) (hrB1 : rB ≤ 1) (hrC0 : 0 ≤ rC) (hrC1 : rC ≤ 1) :
    diamondEventProb (diamondJointPMF qA rB rC hqA0 hqA1 hrB0 hrB1 hrC0 hrC1)
      (fun x ↦ x.2.1 && x.2.2) = qA * rB * rC := by
  simp [diamondEventProb_def, Fintype.sum_prod_type, toReal_diamondJointPMF_apply]

/-- Unconditional merge failure probability is $\mathbb{P}(D = 0) = 1 - q_A r_B r_C$. -/
theorem diamond_unconditional_fail_prob (qA rB rC : ℝ) (hqA0 : 0 ≤ qA) (hqA1 : qA ≤ 1)
    (hrB0 : 0 ≤ rB) (hrB1 : rB ≤ 1) (hrC0 : 0 ≤ rC) (hrC1 : rC ≤ 1) :
    diamondEventProb (diamondJointPMF qA rB rC hqA0 hqA1 hrB0 hrB1 hrC0 hrC1)
      (fun x ↦ !(x.2.1 && x.2.2)) = 1 - qA * rB * rC := by
  simp [diamondEventProb_def, Fintype.sum_prod_type, toReal_diamondJointPMF_apply]; ring

/-- Conditional merge success probability given shared source failure $A = 0$ is $0$. -/
theorem diamond_cond_success_given_source_fail (qA rB rC : ℝ) (hqA0 : 0 ≤ qA) (hqA1 : qA ≤ 1)
    (hrB0 : 0 ≤ rB) (hrB1 : rB ≤ 1) (hrC0 : 0 ≤ rC) (hrC1 : rC ≤ 1) :
    let μ := diamondJointPMF qA rB rC hqA0 hqA1 hrB0 hrB1 hrC0 hrC1
    diamondEventProb μ (fun x ↦ !x.1 && (x.2.1 && x.2.2)) /
      diamondEventProb μ (fun x ↦ !x.1) = 0 := by
  intro μ; rw [show diamondEventProb μ (fun x ↦ !x.1 && (x.2.1 && x.2.2)) = 0 by
    simp [μ, diamondEventProb_def, Fintype.sum_prod_type, toReal_diamondJointPMF_apply], zero_div]

/-- Conditional merge failure probability given $A = 0$ equals $1$ whenever $q_A < 1$. -/
theorem diamond_cond_fail_given_source_fail (qA rB rC : ℝ) (hqA0 : 0 ≤ qA) (hqA1 : qA < 1)
    (hrB0 : 0 ≤ rB) (hrB1 : rB ≤ 1) (hrC0 : 0 ≤ rC) (hrC1 : rC ≤ 1) :
    let μ := diamondJointPMF qA rB rC hqA0 hqA1.le hrB0 hrB1 hrC0 hrC1
    diamondEventProb μ (fun x ↦ !x.1 && !(x.2.1 && x.2.2)) /
      diamondEventProb μ (fun x ↦ !x.1) = 1 := by
  intro μ
  rw [show diamondEventProb μ (fun x ↦ !x.1 && !(x.2.1 && x.2.2)) = 1 - qA by
      simp [μ, diamondEventProb_def, Fintype.sum_prod_type, toReal_diamondJointPMF_apply],
    show diamondEventProb μ (fun x ↦ !x.1) = 1 - qA by
      simp [μ, diamondEventProb_def, Fintype.sum_prod_type, toReal_diamondJointPMF_apply],
    div_self (sub_ne_zero.mpr hqA1.ne')]

/-- **Diamond conditional fragility ratio**: for $q_A \in (0, 1)$ and $r_B, r_C \in (0, 1]$,
$\mathbb{P}(D = 0 \mid A = 0) / \mathbb{P}(D = 0) = 1 / (1 - q_A r_B r_C) > 1$. -/
theorem diamond_fragility_ratio_gt_one {qA rB rC : ℝ} (hqA0 : 0 < qA) (hqA1 : qA < 1)
    (hrB0 : 0 < rB) (hrB1 : rB ≤ 1) (hrC0 : 0 < rC) (hrC1 : rC ≤ 1) :
    let μ := diamondJointPMF qA rB rC hqA0.le hqA1.le hrB0.le hrB1 hrC0.le hrC1
    let p_uncond := diamondEventProb μ (fun x ↦ !(x.2.1 && x.2.2))
    let p_cond := diamondEventProb μ (fun x ↦ !x.1 && !(x.2.1 && x.2.2)) /
      diamondEventProb μ (fun x ↦ !x.1)
    p_uncond < p_cond ∧ 1 < p_cond / p_uncond ∧ p_cond / p_uncond = 1 / (1 - qA * rB * rC) := by
  intro μ p_uncond p_cond
  have hu := diamond_unconditional_fail_prob qA rB rC hqA0.le hqA1.le hrB0.le hrB1 hrC0.le hrC1
  have hc := diamond_cond_fail_given_source_fail qA rB rC hqA0.le hqA1 hrB0.le hrB1 hrC0.le hrC1
  have hprod_pos : 0 < qA * rB * rC := mul_pos (mul_pos hqA0 hrB0) hrC0
  have hprod_lt : qA * rB * rC < 1 :=
    (mul_le_of_le_one_right (mul_pos hqA0 hrB0).le hrC1).trans_lt
      ((mul_le_of_le_one_right hqA0.le hrB1).trans_lt hqA1)
  change p_uncond = _ at hu; change p_cond = _ at hc; rw [hu, hc]
  exact ⟨by linarith, (one_lt_div (by linarith)).mpr (by linarith), rfl⟩

/-- **Correlated diamond vs. independent marginals (Table 1)**: compared to independent parents
with identical marginals $q_B = q_A r_B, q_C = q_A r_C$, the correlated diamond achieves strictly
higher average quality ($q_A r_B r_C > q_B q_C$), yet collapses to $0$ when $A = 0$. -/
theorem diamond_vs_independent_marginals {qA rB rC : ℝ} (hqA0 : 0 < qA) (hqA1 : qA < 1)
    (hrB0 : 0 < rB) (hrB1 : rB ≤ 1) (hrC0 : 0 < rC) (hrC1 : rC ≤ 1) :
    let μ := diamondJointPMF qA rB rC hqA0.le hqA1.le hrB0.le hrB1 hrC0.le hrC1
    let qB := diamondEventProb μ (fun x ↦ x.2.1)
    let qC := diamondEventProb μ (fun x ↦ x.2.2)
    qB * qC < diamondEventProb μ (fun x ↦ x.2.1 && x.2.2) ∧
      diamondEventProb μ (fun x ↦ !x.1 && (x.2.1 && x.2.2)) /
        diamondEventProb μ (fun x ↦ !x.1) = 0 ∧
      0 < qB * qC := by
  intro μ qB qC
  have hqB := diamondJointPMF_marginal_B qA rB rC hqA0.le hqA1.le hrB0.le hrB1 hrC0.le hrC1
  have hqC := diamondJointPMF_marginal_C qA rB rC hqA0.le hqA1.le hrB0.le hrB1 hrC0.le hrC1
  change qB = _ at hqB; change qC = _ at hqC
  rw [hqB, hqC,
    diamond_unconditional_success_prob qA rB rC hqA0.le hqA1.le hrB0.le hrB1 hrC0.le hrC1,
    diamond_cond_success_given_source_fail qA rB rC hqA0.le hqA1.le hrB0.le hrB1 hrC0.le hrC1]
  have hpos : 0 < qA * rB * rC := mul_pos (mul_pos hqA0 hrB0) hrC0
  exact ⟨by rw [show (qA * rB) * (qA * rC) = qA * (qA * rB * rC) by ring]; exact
      mul_lt_of_lt_one_left hpos hqA1,
    rfl, mul_pos (mul_pos hqA0 hrB0) (mul_pos hqA0 hrC0)⟩

end Papers.arxiv_2606_15563

end

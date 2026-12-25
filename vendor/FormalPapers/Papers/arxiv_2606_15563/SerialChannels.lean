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
public import PaperLib.InformationTheory.Entropy.Conditional

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Serial Channel Composition, Data Processing Inequality, and BSC Cascades

Formalizes the serial discrete memoryless channel composition operator and Data Processing
Inequality used for the multi-stage delegation cascade analysis of `arXiv:2606.15563v1` (Section 1,
Theorem 1):

- **Serial channel composition**: `channelComp`, associativity `channelComp_assoc`, and unit laws
  `channelComp_pure_left` and `channelComp_pure_right`.
- **Cascade Data Processing Inequality**: `infoCapacity_channelComp_le_left` ($C(W_1 \circ W_2) \le
  C(W_1)$) and `infoCapacity_channelComp_le_right` ($C(W_1 \circ W_2) \le C(W_2)$) proved via
  `condMutualInfoRVReal` vanishing on the Markov chain $X \to Y \to Z$.
- **Two-stage BSC cascade**: `channelComp_binarySymmetricChannel` ($\mathrm{BSC}(\alpha) \circ
  \mathrm{BSC}(\beta) = \mathrm{BSC}(\alpha \star \beta)$), the strict capacity drop
  `cascade_composed_capacity_strict_lt_of_two_noisy`, and the sharp noiseless equality case
  `cascade_composed_capacity_eq_of_noiseless`.

## Main declarations

- `Papers.arxiv_2606_15563.channelComp`,
  `Papers.arxiv_2606_15563.channelComp_assoc`,
  `Papers.arxiv_2606_15563.channelComp_pure_left`,
  `Papers.arxiv_2606_15563.channelComp_pure_right`.
- `Papers.arxiv_2606_15563.infoCapacity_channelComp_le_left`,
  `Papers.arxiv_2606_15563.infoCapacity_channelComp_le_right`.
- `Papers.arxiv_2606_15563.channelComp_binarySymmetricChannel`,
  `Papers.arxiv_2606_15563.cascade_composed_capacity_strict_lt_of_two_noisy`,
  `Papers.arxiv_2606_15563.cascade_composed_capacity_eq_of_noiseless`.

## Source correspondence

In `paper_complete.tex` (`arXiv:2606.15563v1`):
- Theorem 1 cascade Data Processing Inequality and binary symmetric composition (lines 812–815):
  `channelComp`, `infoCapacity_channelComp_le_left`, `infoCapacity_channelComp_le_right`,
  `channelComp_binarySymmetricChannel`, `cascade_composed_capacity_strict_lt_of_two_noisy`,
  `cascade_composed_capacity_eq_of_noiseless`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open Filter Set Topology

namespace Papers.arxiv_2606_15563

/-- Serial composition $W_1 \circ W_2$ of two discrete memoryless channels. -/
def channelComp {X Y Z : Type*} (W₁ : InformationTheory.DiscreteChannel X Y)
    (W₂ : InformationTheory.DiscreteChannel Y Z) : InformationTheory.DiscreteChannel X Z :=
  fun x ↦ (W₁ x).bind W₂

/-- Definitional unfolding of `channelComp`. -/
lemma channelComp_def {X Y Z : Type*} (W₁ : InformationTheory.DiscreteChannel X Y)
    (W₂ : InformationTheory.DiscreteChannel Y Z) :
    channelComp W₁ W₂ = fun x ↦ (W₁ x).bind W₂ := by rfl

/-- Serial composition of discrete channels is associative. -/
theorem channelComp_assoc {X Y Z W : Type*}
    (W₁ : InformationTheory.DiscreteChannel X Y)
    (W₂ : InformationTheory.DiscreteChannel Y Z)
    (W₃ : InformationTheory.DiscreteChannel Z W) :
    channelComp (channelComp W₁ W₂) W₃ = channelComp W₁ (channelComp W₂ W₃) := by
  ext x w
  simp [channelComp_def, PMF.bind_bind]

/-- Composing on the left with `PMF.pure` is the identity. -/
@[simp]
theorem channelComp_pure_left {X Y : Type*} (W : InformationTheory.DiscreteChannel X Y) :
    channelComp PMF.pure W = W := by
  ext x y; simp [channelComp_def]

/-- Composing on the right with `PMF.pure` is the identity. -/
@[simp]
theorem channelComp_pure_right {X Y : Type*} (W : InformationTheory.DiscreteChannel X Y) :
    channelComp W PMF.pure = W := by
  ext x y; simp [channelComp_def]

private def cascadeJointPMF {X Y Z : Type*} (p : PMF X)
    (W₁ : InformationTheory.DiscreteChannel X Y)
    (W₂ : InformationTheory.DiscreteChannel Y Z) : PMF (X × Y × Z) :=
  p.bind fun x ↦ (W₁ x).bind fun y ↦ (W₂ y).map fun z ↦ (x, y, z)

private lemma cascadeJointPMF_apply {X Y Z : Type*} (p : PMF X)
    (W₁ : InformationTheory.DiscreteChannel X Y)
    (W₂ : InformationTheory.DiscreteChannel Y Z) (x : X) (y : Y) (z : Z) :
    cascadeJointPMF p W₁ W₂ (x, y, z) = p x * W₁ x y * W₂ y z := by
  simp only [cascadeJointPMF, PMF.bind_apply]
  rw [tsum_eq_single x]
  · rw [tsum_eq_single y]
    · rw [PMF.map_apply, tsum_eq_single z]
      · simp [mul_assoc]
      · intro z' hz'; simp [hz'.symm]
    · intro y' hy'
      have h0 : ((W₂ y').map fun z' ↦ (x, y', z')) (x, y, z) = 0 := by
        rw [PMF.map_apply, ENNReal.tsum_eq_zero]
        intro z'
        have hne : (x, y', z') ≠ (x, y, z) := fun h ↦ hy' (Prod.mk.inj (Prod.mk.inj h).2).1
        simp [hne.symm]
      rw [h0, mul_zero]
  · intro x' hx'
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.mpr fun y' ↦ ?_)
    have h1 : ((W₂ y').map fun z' ↦ (x', y', z')) (x, y, z) = 0 := by
      rw [PMF.map_apply, ENNReal.tsum_eq_zero]
      intro z'
      have hne : (x', y', z') ≠ (x, y, z) := fun h ↦ hx' (Prod.mk.inj h).1
      simp [hne.symm]
    rw [h1, mul_zero]

private lemma cascadeJointPMF_real_apply {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] (p : PMF X)
    (W₁ : InformationTheory.DiscreteChannel X Y)
    (W₂ : InformationTheory.DiscreteChannel Y Z) (x : X) (y : Y) (z : Z) :
    (cascadeJointPMF p W₁ W₂).toMeasure.real {(x, y, z)} =
      (p x).toReal * (W₁ x y).toReal * (W₂ y z).toReal := by
  rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    cascadeJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]

private lemma measureReal_finset_eq_sum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ]
    (s : Finset α) :
    μ.real (s : Set α) = ∑ a ∈ s, μ.real {a} := by
  rw [MeasureTheory.Measure.real, ← MeasureTheory.sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ MeasureTheory.measure_ne_top μ _]
  rfl

private lemma cascade_channelMutualInfo_le_stages {X Y Z : Type*} [Fintype X] [Fintype Y]
    [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] (p : PMF X)
    (W₁ : InformationTheory.DiscreteChannel X Y)
    (W₂ : InformationTheory.DiscreteChannel Y Z) :
    InformationTheory.channelMutualInfo p (channelComp W₁ W₂) ≤
      InformationTheory.channelMutualInfo p W₁ ∧
    InformationTheory.channelMutualInfo p (channelComp W₁ W₂) ≤
      InformationTheory.channelMutualInfo (InformationTheory.channelOutputPMF p W₁) W₂ := by
  classical
  let P : MeasureTheory.Measure (X × Y × Z) := (cascadeJointPMF p W₁ W₂).toMeasure
  have hP_sing : ∀ (x : X) (y : Y) (z : Z), P {(x, y, z)} = p x * W₁ x y * W₂ y z := by
    intro x y z; dsimp [P]
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), cascadeJointPMF_apply]
  have hP_real : ∀ (x : X) (y : Y) (z : Z),
      P.real {(x, y, z)} = (p x).toReal * (W₁ x y).toReal * (W₂ y z).toReal :=
    cascadeJointPMF_real_apply p W₁ W₂
  let U : X × Y × Z → X := Prod.fst
  let V : X × Y × Z → Z := fun ω ↦ ω.2.2
  let W : X × Y × Z → Y := fun ω ↦ ω.2.1
  have hU_meas : Measurable U := measurable_fst
  have hV_meas : Measurable V := measurable_snd.comp measurable_snd
  have hW_meas : Measurable W := measurable_fst.comp measurable_snd
  have hU : AEMeasurable U P := hU_meas.aemeasurable
  have hV : AEMeasurable V P := hV_meas.aemeasurable
  have hW : AEMeasurable W P := hW_meas.aemeasurable
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have htriple : ∀ (x : X) (y : Y) (z : Z),
      P.real (U ⁻¹' {x} ∩ (V ⁻¹' {z} ∩ W ⁻¹' {y})) =
        (p x).toReal * (W₁ x y).toReal * (W₂ y z).toReal := by
    intro x y z
    have hset : U ⁻¹' {x} ∩ (V ⁻¹' {z} ∩ W ⁻¹' {y}) = {(x, y, z)} := by
      ext ⟨x', y', z'⟩; simp [U, V, W, and_comm]
    rw [hset, hP_real]
  have hUW : ∀ (x : X) (y : Y),
      P.real (U ⁻¹' {x} ∩ W ⁻¹' {y}) = (p x).toReal * (W₁ x y).toReal := by
    intro x y
    have hset : U ⁻¹' {x} ∩ W ⁻¹' {y} =
        (((Finset.univ : Finset Z).image (fun z ↦ (x, y, z)) : Finset (X × Y × Z)) :
          Set (X × Y × Z)) := by
      ext ⟨x', y', z'⟩; simp [U, W, eq_comm]
    rw [hset, measureReal_finset_eq_sum]
    simp only [Finset.sum_image (fun z₁ _ z₂ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2),
      hP_real, ← Finset.mul_sum]
    rw [(W₂ y).sum_toReal_eq_one, mul_one]
  have hVW : ∀ (y : Y) (z : Z),
      P.real (V ⁻¹' {z} ∩ W ⁻¹' {y}) =
        (∑ x' : X, (p x').toReal * (W₁ x' y).toReal) * (W₂ y z).toReal := by
    intro y z
    have hset : V ⁻¹' {z} ∩ W ⁻¹' {y} =
        (((Finset.univ : Finset X).image (fun x' ↦ (x', y, z)) : Finset (X × Y × Z)) :
          Set (X × Y × Z)) := by
      ext ⟨x', y', z'⟩; simp [V, W, and_comm, eq_comm]
    rw [hset, measureReal_finset_eq_sum]
    simp only [Finset.sum_image (fun x₁ _ x₂ _ h ↦ (Prod.mk.inj h).1), hP_real, ← Finset.sum_mul]
  have hW_marg : ∀ y : Y, P.real (W ⁻¹' {y}) = ∑ x' : X, (p x').toReal * (W₁ x' y).toReal := by
    intro y
    have hset : W ⁻¹' {y} =
        ((((Finset.univ : Finset X) ×ˢ (Finset.univ : Finset Z)).image
          (fun xz : X × Z ↦ (xz.1, y, xz.2)) : Finset (X × Y × Z)) :
          Set (X × Y × Z)) := by
      ext ⟨x', y', z'⟩; simp [W, eq_comm]
    rw [hset, measureReal_finset_eq_sum]
    simp only [Finset.sum_image (fun a _ b _ h ↦
        Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2),
      Finset.sum_product, hP_real, ← Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [(W₂ y).sum_toReal_eq_one, mul_one]
  have hcmi0 : InformationTheory.condMutualInfoRVReal U V W P = 0 := by
    rw [InformationTheory.condMutualInfoRVReal_eq_zero_iff hU hV hW]
    intro x z y; rw [htriple, hW_marg, hUW, hVW]; ring
  have hmap_xz : P.map (fun ω ↦ (U ω, V ω)) =
      (InformationTheory.channelJointPMF p (channelComp W₁ W₂)).toMeasure := by
    refine MeasureTheory.Measure.ext_of_singleton fun ⟨x, z⟩ ↦ ?_
    rw [MeasureTheory.Measure.map_apply (hU_meas.prodMk hV_meas) (MeasurableSet.singleton _),
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      InformationTheory.channelJointPMF_apply, channelComp_def, PMF.bind_apply]
    have hset : (fun ω : X × Y × Z ↦ (U ω, V ω)) ⁻¹' {(x, z)} =
        (((Finset.univ : Finset Y).image (fun y ↦ (x, y, z)) : Finset (X × Y × Z)) :
          Set (X × Y × Z)) := by
      ext ⟨x', y', z'⟩; simp [U, V, eq_comm]
    rw [hset, ← MeasureTheory.sum_measure_singleton]
    simp only [Finset.sum_image (fun y₁ _ y₂ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1),
      hP_sing, tsum_fintype, mul_assoc, ← Finset.mul_sum]
  have hmap_xy : P.map (fun ω ↦ (U ω, W ω)) =
      (InformationTheory.channelJointPMF p W₁).toMeasure := by
    refine MeasureTheory.Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
    rw [MeasureTheory.Measure.map_apply (hU_meas.prodMk hW_meas) (MeasurableSet.singleton _),
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      InformationTheory.channelJointPMF_apply]
    have hset : (fun ω : X × Y × Z ↦ (U ω, W ω)) ⁻¹' {(x, y)} =
        (((Finset.univ : Finset Z).image (fun z ↦ (x, y, z)) : Finset (X × Y × Z)) :
          Set (X × Y × Z)) := by
      ext ⟨x', y', z'⟩; simp [U, W, eq_comm]
    rw [hset, ← MeasureTheory.sum_measure_singleton]
    simp only [Finset.sum_image (fun z₁ _ z₂ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2),
      hP_sing, ← Finset.mul_sum]
    have hsum1 : ∑ z : Z, W₂ y z = 1 := by simpa using (W₂ y).tsum_coe
    rw [hsum1, mul_one]
  have hmap_yz : P.map (fun ω ↦ (W ω, V ω)) =
      (InformationTheory.channelJointPMF
        (InformationTheory.channelOutputPMF p W₁) W₂).toMeasure := by
    refine MeasureTheory.Measure.ext_of_singleton fun ⟨y, z⟩ ↦ ?_
    rw [MeasureTheory.Measure.map_apply (hW_meas.prodMk hV_meas) (MeasurableSet.singleton _),
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      InformationTheory.channelJointPMF_apply, InformationTheory.channelOutputPMF_def,
      PMF.bind_apply, tsum_fintype]
    have hset : (fun ω : X × Y × Z ↦ (W ω, V ω)) ⁻¹' {(y, z)} =
        (((Finset.univ : Finset X).image (fun x ↦ (x, y, z)) : Finset (X × Y × Z)) :
          Set (X × Y × Z)) := by
      ext ⟨x', y', z'⟩; simp [W, V, eq_comm]
    rw [hset, ← MeasureTheory.sum_measure_singleton]
    simp only [Finset.sum_image (fun x₁ _ x₂ _ h ↦ (Prod.mk.inj h).1), hP_sing, Finset.sum_mul]
  have hmi_xz : InformationTheory.channelMutualInfo p (channelComp W₁ W₂) =
      (InformationTheory.mutualInfoRV U V P).toReal / Real.log 2 := by
    rw [← InformationTheory.toReal_mutualInfo_channelJointPMF, ← hmap_xz,
      InformationTheory.mutualInfoRV_def]
  have hmi_xy : InformationTheory.channelMutualInfo p W₁ =
      (InformationTheory.mutualInfoRV U W P).toReal / Real.log 2 := by
    rw [← InformationTheory.toReal_mutualInfo_channelJointPMF, ← hmap_xy,
      InformationTheory.mutualInfoRV_def]
  have hmi_yz :
      InformationTheory.channelMutualInfo (InformationTheory.channelOutputPMF p W₁) W₂ =
        (InformationTheory.mutualInfoRV W V P).toReal / Real.log 2 := by
    rw [← InformationTheory.toReal_mutualInfo_channelJointPMF, ← hmap_yz,
      InformationTheory.mutualInfoRV_def]
  have hleft_mi : (InformationTheory.mutualInfoRV U V P).toReal ≤
      (InformationTheory.mutualInfoRV U W P).toReal := by
    rw [InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hW]
    have h1 : InformationTheory.condEntropyRVReal U W P -
        InformationTheory.condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P = 0 := by
      rw [← InformationTheory.condMutualInfoRVReal_eq_cond_sub hU hV hW, hcmi0]
    have h2 : InformationTheory.condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P ≤
        InformationTheory.condEntropyRVReal U V P :=
      InformationTheory.condEntropyRVReal_le_comp_right (h := Prod.fst) hU (hV.prodMk hW)
        measurable_fst
    linarith only [h1, h2]
  have hright_mi : (InformationTheory.mutualInfoRV U V P).toReal ≤
      (InformationTheory.mutualInfoRV W V P).toReal := by
    have hcmi_sym : InformationTheory.condMutualInfoRVReal V U W P = 0 := by
      rwa [InformationTheory.condMutualInfoRVReal_comm hV hU hW]
    rw [InformationTheory.mutualInfoRV_comm hU hV,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hV hU,
      InformationTheory.mutualInfoRV_comm hW hV,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hV hW]
    have h1 : InformationTheory.condEntropyRVReal V W P -
        InformationTheory.condEntropyRVReal V (fun ω ↦ (U ω, W ω)) P = 0 := by
      rw [← InformationTheory.condMutualInfoRVReal_eq_cond_sub hV hU hW, hcmi_sym]
    have h2 : InformationTheory.condEntropyRVReal V (fun ω ↦ (U ω, W ω)) P ≤
        InformationTheory.condEntropyRVReal V U P :=
      InformationTheory.condEntropyRVReal_le_comp_right (h := Prod.fst) hV (hU.prodMk hW)
        measurable_fst
    linarith only [h1, h2]
  exact ⟨by rw [hmi_xz, hmi_xy]; exact div_le_div_of_nonneg_right hleft_mi hlog2.le,
    by rw [hmi_xz, hmi_yz]; exact div_le_div_of_nonneg_right hright_mi hlog2.le⟩

/-- **Cascade Data Processing Inequality (first stage)**: $C(W_1 \circ W_2) \le C(W_1)$. -/
theorem infoCapacity_channelComp_le_left {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W₁ : InformationTheory.DiscreteChannel X Y)
    (W₂ : InformationTheory.DiscreteChannel Y Z) :
    InformationTheory.infoCapacity (channelComp W₁ W₂) ≤ InformationTheory.infoCapacity W₁ := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  by_cases hX : Nonempty X
  · rw [InformationTheory.infoCapacity_def]
    refine csSup_le ⟨_, ⟨PMF.pure (Classical.arbitrary X), rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    exact (cascade_channelMutualInfo_le_stages p W₁ W₂).1.trans
      (InformationTheory.channelMutualInfo_le_infoCapacity p W₁)
  · rw [not_nonempty_iff] at hX
    have hemp : (Set.range fun p : PMF X ↦ InformationTheory.channelMutualInfo p
        (channelComp W₁ W₂)) = ∅ := by
      ext r; simp only [mem_range, mem_empty_iff_false, iff_false, not_exists]
      intro p; exact isEmptyElim p.support_nonempty.some
    have hemp1 : (Set.range fun p : PMF X ↦ InformationTheory.channelMutualInfo p W₁) = ∅ := by
      ext r; simp only [mem_range, mem_empty_iff_false, iff_false, not_exists]
      intro p; exact isEmptyElim p.support_nonempty.some
    rw [InformationTheory.infoCapacity_def, InformationTheory.infoCapacity_def, hemp, hemp1]

/-- **Cascade Data Processing Inequality (second stage)**: $C(W_1 \circ W_2) \le C(W_2)$. -/
theorem infoCapacity_channelComp_le_right {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W₁ : InformationTheory.DiscreteChannel X Y)
    (W₂ : InformationTheory.DiscreteChannel Y Z) :
    InformationTheory.infoCapacity (channelComp W₁ W₂) ≤ InformationTheory.infoCapacity W₂ := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  by_cases hX : Nonempty X
  · rw [InformationTheory.infoCapacity_def]
    refine csSup_le ⟨_, ⟨PMF.pure (Classical.arbitrary X), rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    exact (cascade_channelMutualInfo_le_stages p W₁ W₂).2.trans
      (InformationTheory.channelMutualInfo_le_infoCapacity
        (InformationTheory.channelOutputPMF p W₁) W₂)
  · rw [not_nonempty_iff] at hX
    have hemp : (Set.range fun p : PMF X ↦ InformationTheory.channelMutualInfo p
        (channelComp W₁ W₂)) = ∅ := by
      ext r; simp only [mem_range, mem_empty_iff_false, iff_false, not_exists]
      intro p; exact isEmptyElim p.support_nonempty.some
    rw [InformationTheory.infoCapacity_def, hemp, Real.sSup_empty]
    by_cases hY : Nonempty Y
    · exact InformationTheory.infoCapacity_nonneg W₂
    · rw [not_nonempty_iff] at hY
      have hemp2 : (Set.range fun q : PMF Y ↦ InformationTheory.channelMutualInfo q W₂) = ∅ := by
        ext r; simp only [mem_range, mem_empty_iff_false, iff_false, not_exists]
        intro q; exact isEmptyElim q.support_nonempty.some
      rw [InformationTheory.infoCapacity_def, hemp2, Real.sSup_empty]

/-- Composing two binary symmetric channels $\mathrm{BSC}(\alpha)$ and $\mathrm{BSC}(\beta)$
yields $\mathrm{BSC}(\alpha \star \beta)$. -/
theorem channelComp_binarySymmetricChannel {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    channelComp (InformationTheory.binarySymmetricChannel α hα0 hα1)
      (InformationTheory.binarySymmetricChannel β hβ0 hβ1) =
    InformationTheory.binarySymmetricChannel (InformationTheory.bitXorProb α β)
      (InformationTheory.bitXorProb_nonneg hα0 hα1 hβ0 hβ1)
      (InformationTheory.bitXorProb_le_one hα0 hα1 hβ0 hβ1) := by
  ext x z
  apply (ENNReal.toReal_eq_toReal_iff' ((channelComp _ _ x).apply_ne_top z)
    ((InformationTheory.binarySymmetricChannel _ _ _ x).apply_ne_top z)).mp
  rw [channelComp_def, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    ENNReal.toReal_add
      (ENNReal.mul_ne_top ((InformationTheory.binarySymmetricChannel _ _ _ x).apply_ne_top true)
        ((InformationTheory.binarySymmetricChannel _ _ _ true).apply_ne_top z))
      (ENNReal.mul_ne_top ((InformationTheory.binarySymmetricChannel _ _ _ x).apply_ne_top false)
        ((InformationTheory.binarySymmetricChannel _ _ _ false).apply_ne_top z)),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    InformationTheory.toReal_binarySymmetricChannel_apply,
    InformationTheory.toReal_binarySymmetricChannel_apply,
    InformationTheory.toReal_binarySymmetricChannel_apply,
    InformationTheory.toReal_binarySymmetricChannel_apply,
    InformationTheory.toReal_binarySymmetricChannel_apply,
    InformationTheory.bitXorProb_def]
  cases x <;> cases z <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;> ring

/-- **Two-stage BSC cascade strict drop**: when $0 < \alpha, \beta < 1/2$, composing
$\mathrm{BSC}(\alpha) \circ \mathrm{BSC}(\beta)$ strictly lowers capacity below
$\min(C(\mathrm{BSC}(\alpha)), C(\mathrm{BSC}(\beta)))$. -/
theorem cascade_composed_capacity_strict_lt_of_two_noisy {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    InformationTheory.infoCapacity
      (channelComp (InformationTheory.binarySymmetricChannel α hα0.le (by linarith))
        (InformationTheory.binarySymmetricChannel β hβ0.le (by linarith))) <
    min (InformationTheory.infoCapacity
          (InformationTheory.binarySymmetricChannel α hα0.le (by linarith)))
        (InformationTheory.infoCapacity
          (InformationTheory.binarySymmetricChannel β hβ0.le (by linarith))) := by
  rw [channelComp_binarySymmetricChannel,
    InformationTheory.infoCapacity_binarySymmetricChannel,
    InformationTheory.infoCapacity_binarySymmetricChannel,
    InformationTheory.infoCapacity_binarySymmetricChannel]
  have hxor_gt_α : α < InformationTheory.bitXorProb α β := by
    rw [InformationTheory.bitXorProb_def]; nlinarith
  have hxor_gt_β : β < InformationTheory.bitXorProb α β := by
    rw [InformationTheory.bitXorProb_def]; nlinarith
  have hxor_lt_half : InformationTheory.bitXorProb α β < 1 / 2 := by
    rw [InformationTheory.bitXorProb_def]; nlinarith
  have hmono := Real.qaryEntropyBase_strictMonoOn (by norm_num : 2 ≤ 2)
  have h1 :
      Real.qaryEntropyBase 2 α < Real.qaryEntropyBase 2 (InformationTheory.bitXorProb α β) :=
    hmono ⟨hα0.le, by linarith⟩ ⟨(hα0.trans hxor_gt_α).le, by linarith⟩ hxor_gt_α
  have h2 :
      Real.qaryEntropyBase 2 β < Real.qaryEntropyBase 2 (InformationTheory.bitXorProb α β) :=
    hmono ⟨hβ0.le, by linarith⟩ ⟨(hβ0.trans hxor_gt_β).le, by linarith⟩ hxor_gt_β
  rw [lt_min_iff]
  exact ⟨by linarith, by linarith⟩

/-- When the second stage of a two-stage BSC cascade is noiseless ($\beta = 0$), the composed
capacity attains $\min(C(\mathrm{BSC}(\alpha)), C(\mathrm{BSC}(0)))$. -/
theorem cascade_composed_capacity_eq_of_noiseless {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    InformationTheory.infoCapacity
      (channelComp (InformationTheory.binarySymmetricChannel α hα0 hα1)
        (InformationTheory.binarySymmetricChannel 0 le_rfl zero_le_one)) =
    min (InformationTheory.infoCapacity (InformationTheory.binarySymmetricChannel α hα0 hα1))
      (InformationTheory.infoCapacity
        (InformationTheory.binarySymmetricChannel 0 le_rfl zero_le_one)) := by
  rw [channelComp_binarySymmetricChannel,
    InformationTheory.infoCapacity_binarySymmetricChannel,
    InformationTheory.infoCapacity_binarySymmetricChannel,
    InformationTheory.infoCapacity_binarySymmetricChannel,
    InformationTheory.bitXorProb_def, Real.qaryEntropyBase_zero]
  have hnonneg : 0 ≤ Real.qaryEntropyBase 2 α := Real.qaryEntropyBase_nonneg 2 hα0 hα1
  have harg : α * (1 - 0) + (1 - α) * 0 = α := by ring
  rw [harg]
  exact (min_eq_left (by linarith)).symm

end Papers.arxiv_2606_15563
end

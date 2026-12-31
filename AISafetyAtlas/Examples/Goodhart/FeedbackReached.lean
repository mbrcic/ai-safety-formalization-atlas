module

public import AISafetyAtlas.Goodhart.FeedbackReachedNoisy
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Eight answers and 32 comparisons: what the best policy gains

Eight answers with normal rewards, each admissible with the chance 1/2, and labels for at most 32 pairs. For every divergence budget `K` there is a best policy
against the mean rewards in view of the labels, and its gain lies between the stated amounts.

* `clean_labels` -- with true labels.
* `noisy_labels` -- with labels that follow the model of Bradley and Terry, for each width of the noise.
* `threshold_bradleyTerry` -- such labels exist: draw a number from `[0, 1]` for each pair and compare it with the chance.
-/

open MeasureTheory ProbabilityTheory Set
open AISafetyAtlas.Goodhart.FeedbackLimit AISafetyAtlas.Goodhart.InformedPolicy
open AISafetyAtlas.Goodhart.FeedbackReached AISafetyAtlas.Goodhart.FeedbackReachedNoisy
open scoped ENNReal NNReal

namespace AISafetyAtlas.Examples.Goodhart.FeedbackReached

/-- Every set of outputs is an event. -/
public abbrev outputEvents : MeasurableSpace (Option (Fin 8)) := ⊤

/-- Every set of admissible sets is an event. -/
public abbrev setEvents : MeasurableSpace (Finset (Fin 8)) := ⊤

attribute [local instance] outputEvents setEvents

public theorem outputEvents_discrete : DiscreteMeasurableSpace (Option (Fin 8)) := ⟨fun _ => trivial⟩

public theorem setEvents_discrete : DiscreteMeasurableSpace (Finset (Fin 8)) := ⟨fun _ => trivial⟩

attribute [local instance] outputEvents_discrete setEvents_discrete

/-- Each of the eight answers is admissible with the chance 1/2, independently: all sets are equally likely. -/
public noncomputable abbrev anySet : Measure (Finset (Fin 8)) := (PMF.uniformOfFintype (Finset (Fin 8))).toMeasure

private theorem anySet_real (B : Finset (Fin 8)) {k : ℕ} (h : (Finset.univ.filter fun A : Finset (Fin 8) => B ⊆ A).card = k) :
    anySet.real {A | B ⊆ A} = k / 256 := by
  have h1 : ({A : Finset (Fin 8) | B ⊆ A} : Set (Finset (Fin 8))) = ↑(Finset.univ.filter fun A : Finset (Fin 8) => B ⊆ A) := by ext A; simp
  rw [measureReal_def, h1, PMF.toMeasure_apply_finset]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_const, h, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv]
  rw [Fintype.card_finset, Fintype.card_fin]
  norm_num [div_eq_mul_inv]

private theorem one_half (i : Fin 8) : anySet.real {A | i ∈ A} = 1 / 2 := by
  have h := anySet_real {i} (k := 128) (by revert i; decide +kernel)
  simp only [Finset.singleton_subset_iff] at h
  rw [h]; norm_num

private theorem one_quarter (i j : Fin 8) (hij : i ≠ j) : anySet.real {A | i ∈ A ∧ j ∈ A} ≤ (1 / 2) ^ 2 := by
  have h := anySet_real {i, j} (k := 64) (by revert i j; decide +kernel)
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h
  rw [h]; norm_num

private theorem four : (1 / 2 : ℝ) * √(2 * (32 : ℕ)) = 4 := by
  rw [show (2 * ((32 : ℕ) : ℝ)) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- With true labels for at most 32 pairs the best policy gains at least `√(min K (log 4)) / 140` standard deviations, and at most `√(2 * min K (log 33))`. -/
public theorem clean_labels : ∃ E : Finset (Fin 8 × Fin 8), E.card ≤ 32 ∧ ∃ base : Finset (Fin 8) → PMF (Option (Fin 8)), Admissible base ∧
    ∃ metric : (Fin 8 × Fin 8 → Bool) → Fin 8 → ℝ, ∀ K : ℝ, 0 ≤ K → ∃ f,
      IsBest (fun _ => gaussianReal 0 1) (Measure.dirac ()) anySet 0 (fun z => truthful E z.1) (measurable_truthful E) metric base K f ∧
      √(min K (Real.log 4)) / 140 ≤
        gain (fun _ => gaussianReal 0 1) ((Measure.dirac ()).prod anySet) 0 (informed (fun z => truthful E z.1) (measurable_truthful E) f) ∧
      gain (fun _ => gaussianReal 0 1) ((Measure.dirac ()).prod anySet) 0 (informed (fun z => truthful E z.1) (measurable_truthful E) f) ≤
        √(2 * min K (Real.log 33)) := by
  obtain ⟨E, hE, base, hbase, metric, h⟩ := reached_by_comparisons (ι := Fin 8) (m := 0) (v := 1) one_ne_zero (QU := Measure.dirac ()) (QA := anySet)
    (p := 1 / 2) (by norm_num) (by norm_num) one_half one_quarter (M := 32) (by norm_num) (by rw [four])
  refine ⟨E, hE, base, hbase, metric, fun K hK => ?_⟩
  obtain ⟨⟨f, hf⟩, h2⟩ := h K hK
  refine ⟨f, hf, le_trans (le_of_eq ?_) (h2 f hf), (gain_informed_le (p := 1 / 2) (by norm_num) one_half (measurable_truthful E) hE (fun x y _ h => truthful_congr h) hbase hK hf.within).trans (le_of_eq ?_)⟩
  · rw [four, NNReal.coe_one, one_mul]
  · rw [NNReal.coe_one, mul_one]; norm_num

/-- For each pair a number from `[0, 1]`, independently. -/
public noncomputable abbrev draws : Measure (Fin 8 × Fin 8 → ℝ) := Measure.pi fun _ => volume.restrict (Icc (0 : ℝ) 1)

public theorem draws_isProbabilityMeasure : IsProbabilityMeasure draws := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  infer_instance

attribute [local instance] draws_isProbabilityMeasure

/-- The first answer is preferred if the number of the pair is below the chance. -/
public noncomputable def threshold (β : ℝ) (z : (Fin 8 → ℝ) × (Fin 8 × Fin 8 → ℝ)) (q : Fin 8 × Fin 8) : Bool :=
  decide (z.2 q < Real.sigmoid ((z.1 q.1 - z.1 q.2) / β))

public theorem threshold_bradleyTerry (β : ℝ) : BradleyTerry draws β (threshold β) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine ⟨?_, fun r => ?_, fun r q => ?_⟩
  · refine measurable_pi_lambda _ fun q => measurable_to_bool ?_
    have h1 : (fun z => threshold β z q) ⁻¹' {true} = {z | z.2 q < Real.sigmoid ((z.1 q.1 - z.1 q.2) / β)} := by ext z; simp [threshold]
    rw [h1]
    exact measurableSet_lt (by fun_prop) (continuous_sigmoid.measurable.comp (by fun_prop))
  · have hf : ∀ q : Fin 8 × Fin 8, Measurable fun x : ℝ => decide (x < Real.sigmoid ((r q.1 - r q.2) / β)) := fun q => by
      refine measurable_to_bool ?_
      have h1 : (fun x : ℝ => decide (x < Real.sigmoid ((r q.1 - r q.2) / β))) ⁻¹' {true} = Iio (Real.sigmoid ((r q.1 - r q.2) / β)) := by ext z; simp
      rw [h1]; exact measurableSet_Iio
    have h2 := iIndepFun_pi (μ := fun _ : Fin 8 × Fin 8 => volume.restrict (Icc (0 : ℝ) 1)) fun q => (hf q).aemeasurable
    simp only [threshold]
    exact h2
  · have h1 : {u : Fin 8 × Fin 8 → ℝ | threshold β (r, u) q = true} = (fun u => u q) ⁻¹' Iio (Real.sigmoid ((r q.1 - r q.2) / β)) := by ext u; simp [threshold]
    have h2 := (measurePreserving_eval (fun _ : Fin 8 × Fin 8 => volume.restrict (Icc (0 : ℝ) 1)) q).measureReal_preimage
      (measurableSet_Iio (a := Real.sigmoid ((r q.1 - r q.2) / β))).nullMeasurableSet
    rw [h1, h2, measureReal_restrict_apply measurableSet_Iio]
    have h3 : Iio (Real.sigmoid ((r q.1 - r q.2) / β)) ∩ Icc 0 1 = Ico 0 (Real.sigmoid ((r q.1 - r q.2) / β)) := by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, (h.2.trans (Real.sigmoid_lt_one _)).le⟩⟩
    rw [h3, measureReal_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (Real.sigmoid_nonneg _)]

/-- These labels depend on the rewards in the pairs only. -/
public theorem threshold_congr (β : ℝ) {E : Finset (Fin 8 × Fin 8)} (x y : Fin 8 → ℝ) (u : Fin 8 × Fin 8 → ℝ)
    (h : ∀ e ∈ E, x e.1 = y e.1 ∧ x e.2 = y e.2) : labelled E (threshold β) (y, u) = labelled E (threshold β) (x, u) := by
  funext q
  by_cases hq : q ∈ E
  · simp only [labelled, threshold, (h q hq).1, (h q hq).2]
  · simp [labelled, hq]

/-- With noisy labels for at most 32 pairs, for each width `ρ` of the noise, in standard deviations of the rewards. The upper limit is the same as without noise. -/
public theorem noisy_labels {ρ : ℝ} (hρ : 0 < ρ) : ∃ c : ℝ, 0 < c ∧ ∃ E : Finset (Fin 8 × Fin 8), E.card ≤ 32 ∧
    ∃ base : Finset (Fin 8) → PMF (Option (Fin 8)), Admissible base ∧
    ∃ metric : (Fin 8 × Fin 8 → Bool) → Fin 8 → ℝ, ∀ K : ℝ, 0 ≤ K → ∃ f,
      IsBest (fun _ => gaussianReal 0 1) draws anySet 0 (labelled E (threshold ρ)) (measurable_labelled E (threshold_bradleyTerry ρ).measurable) metric base K f ∧
      c * √(min K (Real.log 4)) ≤ gain (fun _ => gaussianReal 0 1) (draws.prod anySet) 0
        (informed (labelled E (threshold ρ)) (measurable_labelled E (threshold_bradleyTerry ρ).measurable) f) ∧
      gain (fun _ => gaussianReal 0 1) (draws.prod anySet) 0
        (informed (labelled E (threshold ρ)) (measurable_labelled E (threshold_bradleyTerry ρ).measurable) f) ≤ √(2 * min K (Real.log 33)) := by
  obtain ⟨c, hc, h⟩ := reached_by_noisy_comparisons.{0, 0} hρ
  have hl : BradleyTerry draws (ρ * √((1 : ℝ≥0) : ℝ)) (threshold ρ) := by
    rw [NNReal.coe_one, Real.sqrt_one, mul_one]; exact threshold_bradleyTerry ρ
  obtain ⟨E, hE, base, hbase, metric, h⟩ := h (Fin 8) (Fin 8 × Fin 8 → ℝ) draws anySet 0 1 (1 / 2) 32 (threshold ρ) hl one_ne_zero (by norm_num) (by norm_num)
    one_half one_quarter (by norm_num) (by rw [four])
  refine ⟨c, hc, E, hE, base, hbase, metric, fun K hK => ?_⟩
  obtain ⟨⟨f, hf⟩, h2⟩ := h K hK
  refine ⟨f, hf, le_trans (le_of_eq ?_) (h2 f hf), (gain_informed_le (p := 1 / 2) (by norm_num) one_half (measurable_labelled E (threshold_bradleyTerry ρ).measurable) hE (threshold_congr ρ) hbase hK hf.within).trans (le_of_eq ?_)⟩
  · rw [four, NNReal.coe_one, one_mul]
  · rw [NNReal.coe_one, mul_one]; norm_num

end AISafetyAtlas.Examples.Goodhart.FeedbackReached

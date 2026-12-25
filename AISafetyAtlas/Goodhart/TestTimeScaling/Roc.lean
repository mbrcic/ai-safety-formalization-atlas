module

public import AISafetyAtlas.Goodhart.BestOfN
public import AISafetyAtlas.Goodhart.TestTimeScaling.Curve
public import Mathlib.Probability.CDF

/-!
# The ROC curve of a verifier, and best of `N` read off it

Answers have an arbitrary law `μ`, a measurable set `R` of them is right, and a
measurable score `s` is all the verifier gives.

* `roc μ R s` -- the ROC curve (print's Definition 1).
* `bestOfN_eq_bonAcc` -- keeping a best-scored of `N` independent answers is right
  with probability `bonAcc (μ R) (roc μ R s) N` (print's Proposition 4), whatever the
  rule for picking among equals.
* `auroc_eq` -- the area under the curve compares one right with one wrong answer.

Print assumes that the score is discrete or has a density. The theorems here
assume only that no single score has positive probability among the *wrong*
answers. That covers every score with a density; discrete scores are in `Ties`.

The proof rests on `map_accept_eq`: the share of wrong answers that outscore a
random wrong answer is uniform on `[0, 1]`.
-/

open Filter MeasureTheory ProbabilityTheory Set AISafetyAtlas.Goodhart.BestOfN
open scoped Topology ENNReal

namespace AISafetyAtlas.Goodhart.TestTimeScaling

universe u

variable {α : Type u} [MeasurableSpace α]

/-- The share of `ν` that a threshold `τ` accepts. -/
@[expose] public noncomputable def accept (ν : Measure α) (s : α → ℝ) (τ : ℝ) : ℝ :=
  ν.real {x | τ ≤ s x}

public theorem accept_antitone (ν : Measure α) [IsFiniteMeasure ν] (s : α → ℝ) :
    Antitone (accept ν s) := fun _ _ h => measureReal_mono fun _ hx => h.trans hx

public theorem accept_nonneg (ν : Measure α) (s : α → ℝ) (τ : ℝ) : 0 ≤ accept ν s τ :=
  measureReal_nonneg

public theorem accept_le_one (ν : Measure α) [IsProbabilityMeasure ν] (s : α → ℝ) (τ : ℝ) :
    accept ν s τ ≤ 1 := measureReal_le_one

private theorem accept_eq_cdf {ν : Measure α} [IsProbabilityMeasure ν] {s : α → ℝ}
    (hs : Measurable s) (hna : ∀ c, ν (s ⁻¹' {c}) = 0) (τ : ℝ) :
    accept ν s τ = 1 - cdf (ν.map s) τ := by
  have := Measure.isProbabilityMeasure_map (μ := ν) hs.aemeasurable
  have h1 : {x | τ ≤ s x} = {x | s x < τ}ᶜ := by ext x; simp
  have h2 : ν.real {x | s x < τ} = ν.real {x | s x ≤ τ} := by
    refine measureReal_congr ?_
    have : ∀ᵐ x ∂ν, s x ≠ τ := by
      rw [ae_iff]; simp only [ne_eq, not_not]; exact hna τ
    filter_upwards [this] with x hx
    exact propext ⟨le_of_lt, fun h => lt_of_le_of_ne h hx⟩
  rw [accept, h1, probReal_compl_eq_one_sub (measurableSet_lt hs measurable_const), h2,
    cdf_eq_real, map_measureReal_apply hs measurableSet_Iic]
  rfl

public theorem accept_continuous {ν : Measure α} [IsProbabilityMeasure ν] {s : α → ℝ}
    (hs : Measurable s) (hna : ∀ c, ν (s ⁻¹' {c}) = 0) : Continuous (accept ν s) := by
  have := Measure.isProbabilityMeasure_map (μ := ν) hs.aemeasurable
  have hc : Continuous (cdf (ν.map s)) := by
    refine continuous_iff_continuousAt.2 fun c => ?_
    rw [(monotone_cdf _).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
    have h : (cdf (ν.map s)).measure {c} = 0 := by
      rw [measure_cdf, Measure.map_apply hs (measurableSet_singleton c), hna]
    rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at h
    exact le_antisymm ((monotone_cdf _).leftLim_le le_rfl) h
  rw [show accept ν s = fun τ => 1 - cdf (ν.map s) τ from funext (accept_eq_cdf hs hna)]
  fun_prop

/-- Every rate strictly between `0` and `1` is the acceptance rate of a threshold. -/
public theorem exists_accept_eq {ν : Measure α} [IsProbabilityMeasure ν] {s : α → ℝ}
    (hs : Measurable s) (hna : ∀ c, ν (s ⁻¹' {c}) = 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ c, accept ν s c = t := by
  have := Measure.isProbabilityMeasure_map (μ := ν) hs.aemeasurable
  have hf := funext (accept_eq_cdf hs hna)
  have h0 : Tendsto (accept ν s) atTop (𝓝 0) := by
    rw [hf]; simpa using (tendsto_cdf_atTop (ν.map s)).const_sub 1
  have h1 : Tendsto (accept ν s) atBot (𝓝 1) := by
    rw [hf]; simpa using (tendsto_cdf_atBot (ν.map s)).const_sub 1
  obtain ⟨a, ha⟩ := (h0.eventually (gt_mem_nhds ht.1)).exists
  obtain ⟨b, hb⟩ := (h1.eventually (lt_mem_nhds ht.2)).exists
  exact mem_range_of_exists_le_of_exists_ge (accept_continuous hs hna) ⟨a, ha.le⟩ ⟨b, hb.le⟩

/-- **The rate at which `ν` outscores a `ν`-random answer is uniform on `[0, 1]`**
when the score has no atom. -/
public theorem map_accept_eq {ν : Measure α} [IsProbabilityMeasure ν] {s : α → ℝ}
    (hs : Measurable s) (hna : ∀ c, ν (s ⁻¹' {c}) = 0) :
    ν.map (fun x => accept ν s (s x)) = volume.restrict (Icc (0 : ℝ) 1) := by
  have hanti := accept_antitone ν s
  have hm : Measurable fun x => accept ν s (s x) := hanti.measurable.comp hs
  have := Measure.isProbabilityMeasure_map (μ := ν) hm.aemeasurable
  have hlt : ∀ t ∈ Ioo (0 : ℝ) 1, ν {x | accept ν s (s x) < t} ≤ ENNReal.ofReal t := by
    intro t ht
    obtain ⟨c, hc⟩ := exists_accept_eq hs hna ht
    refine (measure_mono fun x (hx : accept ν s (s x) < t) => ?_).trans
      (le_of_eq (by rw [← hc, accept, ofReal_measureReal]))
    by_contra h
    exact (hanti (not_le.1 h).le).not_gt (hc ▸ hx)
  have hle : ∀ t ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal t ≤ ν {x | accept ν s (s x) ≤ t} := by
    intro t ht
    obtain ⟨c, hc⟩ := exists_accept_eq hs hna ht
    have h : ENNReal.ofReal t = ν {x | c ≤ s x} := by rw [← hc, accept, ofReal_measureReal]
    rw [h]
    exact measure_mono fun x (hx : c ≤ s x) => (hanti hx).trans hc.le
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  change ν {x | accept ν s (s x) ≤ t} = _
  rcases lt_or_ge t 0 with ht0 | ht0
  · have h1 : {x | accept ν s (s x) ≤ t} = ∅ := by
      ext x; simpa using ht0.trans_le (accept_nonneg ν s _)
    have h2 : Iic t ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨h, h', -⟩; linarith
    rw [h1, h2]; simp
  rcases le_or_gt 1 t with ht1 | ht1
  · have h1 : {x | accept ν s (s x) ≤ t} = univ := by
      ext x; simpa using (accept_le_one ν s _).trans ht1
    have h2 : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 1 :=
      inter_eq_right.2 fun x hx => hx.2.trans ht1
    rw [h1, h2]; simp
  have h2 : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht1.le⟩⟩
  rw [h2, Real.volume_Icc, sub_zero]
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto (x := 𝓝[>] t) (f := fun r => ENNReal.ofReal r)
      ((ENNReal.continuous_ofReal.tendsto t).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT ht1] with r hr
    exact (measure_mono fun x (hx : _ ≤ t) => lt_of_le_of_lt hx hr.1).trans
      (hlt r ⟨ht0.trans_lt hr.1, hr.2⟩)
  · rcases ht0.eq_or_lt with rfl | h
    · simp
    · exact hle t ⟨h, ht1⟩

/-! ## The ROC curve -/

variable (μ : Measure α) (R : Set α) (s : α → ℝ)

/-- The true positive rate of the threshold `τ`. -/
@[expose] public noncomputable def tpr (τ : ℝ) : ℝ := accept (μ[|R]) s τ

/-- The false positive rate of the threshold `τ`. -/
@[expose] public noncomputable def fpr (τ : ℝ) : ℝ := accept (μ[|Rᶜ]) s τ

/-- **The ROC curve** (print's Definition 1): the best true positive rate of a
threshold whose false positive rate is at most `F`. -/
@[expose] public noncomputable def roc (F : ℝ) : ℝ := sSup (tpr μ R s '' {τ | fpr μ R s τ ≤ F})


variable {μ R s}

private theorem tpr_bddAbove [IsProbabilityMeasure μ] (F : ℝ) :
    BddAbove (tpr μ R s '' {τ | fpr μ R s τ ≤ F}) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨τ, -, rfl⟩
  rcases eq_or_ne (μ R) 0 with h | h
  · simp [tpr, accept, cond_eq_zero_of_meas_eq_zero h]
  · have := cond_isProbabilityMeasure h
    exact accept_le_one _ _ _

/-- A threshold's true positive rate is at most the ROC curve at its false
positive rate. -/
public theorem tpr_le_roc [IsProbabilityMeasure μ] {F τ : ℝ} (h : fpr μ R s τ ≤ F) :
    tpr μ R s τ ≤ roc μ R s F := le_csSup (tpr_bddAbove F) ⟨τ, h, rfl⟩

public theorem roc_nonneg (F : ℝ) : 0 ≤ roc μ R s F := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨τ, -, rfl⟩
  exact accept_nonneg _ _ _

/-- Lenient thresholds accept everything. -/
public theorem tendsto_accept_atBot (ν : Measure α) [IsProbabilityMeasure ν]
    (hs : Measurable s) : Tendsto (accept ν s) atBot (𝓝 1) := by
  have := Measure.isProbabilityMeasure_map (μ := ν) hs.aemeasurable
  have h := tendsto_measure_Ici_atBot (ν.map s)
  rw [measure_univ] at h
  have h2 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  refine h2.congr fun τ => ?_
  simp only [Function.comp, Measure.map_apply hs measurableSet_Ici]
  rfl

/-- The ROC curve of a measurable score is a ROC curve in the sense of `IsRocCurve`. -/
public theorem isRocCurve_roc [IsProbabilityMeasure μ] (hs : Measurable s) (hR : μ R ≠ 0)
    (hRc : μ Rᶜ ≠ 0) : IsRocCurve (roc μ R s) := by
  have := cond_isProbabilityMeasure hR
  have := cond_isProbabilityMeasure hRc
  refine ⟨fun x _ y _ hxy => ?_, roc_nonneg 0, le_antisymm ?_ ?_⟩
  · refine Real.sSup_le ?_ (roc_nonneg y)
    rintro _ ⟨τ, hτ, rfl⟩
    exact tpr_le_roc (le_trans hτ hxy)
  · refine Real.sSup_le ?_ zero_le_one
    rintro _ ⟨τ, -, rfl⟩
    exact accept_le_one _ _ _
  · exact le_of_tendsto' (tendsto_accept_atBot (μ[|R]) hs) fun τ =>
      tpr_le_roc (accept_le_one _ _ _)

/-- The share of all answers that a threshold accepts. -/
public theorem accept_eq [IsProbabilityMeasure μ] (hR : MeasurableSet R) (hR0 : μ R ≠ 0)
    (hRc : μ Rᶜ ≠ 0) (hs : Measurable s) (τ : ℝ) :
    accept μ s τ = μ.real R * tpr μ R s τ + (1 - μ.real R) * fpr μ R s τ := by
  have hm : MeasurableSet {x | τ ≤ s x} := measurableSet_le measurable_const hs
  have h1 : μ.real R ≠ 0 := by simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using hR0
  have h2 : μ.real Rᶜ ≠ 0 := by simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using hRc
  have key : ∀ A : Set α, MeasurableSet A → μ.real A ≠ 0 →
      μ.real A * accept (μ[|A]) s τ = μ.real (A ∩ {x | τ ≤ s x}) := fun A hA h => by
    rw [accept, measureReal_def (μ[|A]), cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv]
    exact mul_inv_cancel_left₀ h _
  rw [← probReal_compl_eq_one_sub hR, tpr, fpr, key R hR h1, key Rᶜ hR.compl h2, accept,
    inter_comm R, inter_comm Rᶜ, ← Set.sdiff_eq, measureReal_inter_add_sdiff hR]

/-- For almost every wrong answer, its own threshold lies on the ROC curve. -/
private theorem roc_fpr_ae [IsProbabilityMeasure μ] (hs : Measurable s)
    (hRc : μ Rᶜ ≠ 0) (hna : ∀ c, μ[|Rᶜ] (s ⁻¹' {c}) = 0) :
    ∀ᵐ x ∂μ[|Rᶜ], roc μ R s (fpr μ R s (s x)) = tpr μ R s (s x) := by
  have := cond_isProbabilityMeasure hRc
  have hm : Measurable fun x => fpr μ R s (s x) :=
    (accept_antitone _ s).measurable.comp hs
  have hbad : ∀ᵐ x ∂μ[|Rᶜ], ∀ q : ℚ, fpr μ R s (s x) ≠ fpr μ R s q := by
    refine ae_all_iff.2 fun q => ?_
    have h0 : (μ[|Rᶜ]).map (fun x => fpr μ R s (s x)) {fpr μ R s q} = 0 := by
      have := map_accept_eq (ν := μ[|Rᶜ]) hs hna
      rw [show (fun x => fpr μ R s (s x)) = fun x => accept (μ[|Rᶜ]) s (s x) from rfl, this]
      simp
    rw [Measure.map_apply hm (measurableSet_singleton _)] at h0
    rw [ae_iff]; simp only [ne_eq, not_not]; exact h0
  filter_upwards [hbad] with x hx
  refine le_antisymm (Real.sSup_le ?_ (accept_nonneg _ _ _)) (tpr_le_roc le_rfl)
  rintro _ ⟨τ, hτ, rfl⟩
  refine accept_antitone _ s (le_of_not_gt fun hlt => ?_)
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
  exact hx q (le_antisymm (accept_antitone _ s h2.le) ((accept_antitone _ s h1.le).trans hτ))

/-- The error of one retained wrong answer, integrated over the wrong answers, is
an integral over the ROC curve. -/
private theorem integral_below [IsProbabilityMeasure μ] (hR : MeasurableSet R) (hR0 : μ R ≠ 0)
    (hRc : μ Rᶜ ≠ 0) (hs : Measurable s) (hna : ∀ c, μ[|Rᶜ] (s ⁻¹' {c}) = 0) (n : ℕ) :
    ∫ x, μ.real {y | s y < s x} ^ n ∂μ[|Rᶜ] =
      ∫ F in (0 : ℝ)..1, reject (μ.real R) (roc μ R s) F ^ n := by
  have := cond_isProbabilityMeasure hRc
  have hroc := isRocCurve_roc hs hR0 hRc
  have hm : Measurable fun x => accept (μ[|Rᶜ]) s (s x) := (accept_antitone _ s).measurable.comp hs
  have hpt : ∀ᵐ x ∂μ[|Rᶜ], μ.real {y | s y < s x} ^ n =
      reject (μ.real R) (roc μ R s) (accept (μ[|Rᶜ]) s (s x)) ^ n := by
    filter_upwards [roc_fpr_ae hs hRc hna] with x hx
    have h1 : {y | s y < s x} = {y | s x ≤ s y}ᶜ := by ext; simp
    rw [h1, probReal_compl_eq_one_sub (measurableSet_le measurable_const hs)]
    have h2 := accept_eq hR hR0 hRc hs (s x)
    unfold accept at h2
    rw [h2, reject]
    have h3 : roc μ R s (accept (μ[|Rᶜ]) s (s x)) = tpr μ R s (s x) := hx
    rw [h3, fpr]; ring
  have hint : AEStronglyMeasurable (fun F => reject (μ.real R) (roc μ R s) F ^ n)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    have h := reject_pow_intervalIntegrable hroc (π := μ.real R) measureReal_nonneg measureReal_le_one n
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at h
    exact h.aestronglyMeasurable
  rw [integral_congr_ae hpt, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← map_accept_eq hs hna,
    integral_map hm.aemeasurable (by rwa [map_accept_eq hs hna])]


/-- **The area under the curve is the chance that a right answer scores at least as
high as a wrong one**, for one independent draw of each (print's `H(1, 1)`). -/
public theorem auroc_eq [IsProbabilityMeasure μ] (hs : Measurable s) (hR0 : μ R ≠ 0)
    (hRc : μ Rᶜ ≠ 0) (hna : ∀ c, μ[|Rᶜ] (s ⁻¹' {c}) = 0) :
    ((μ[|Rᶜ]).prod (μ[|R])).real {p | s p.1 ≤ s p.2} = ∫ F in (0 : ℝ)..1, roc μ R s F := by
  have := cond_isProbabilityMeasure hR0
  have := cond_isProbabilityMeasure hRc
  have hm : Measurable fun x => accept (μ[|Rᶜ]) s (s x) := (accept_antitone _ s).measurable.comp hs
  have hS : MeasurableSet {p : α × α | s p.1 ≤ s p.2} :=
    measurableSet_le (hs.comp measurable_fst) (hs.comp measurable_snd)
  have hint : AEStronglyMeasurable (roc μ R s) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Icc
      (isRocCurve_roc hs hR0 hRc).mono).aestronglyMeasurable
  have h1 : ((μ[|Rᶜ]).prod (μ[|R])).real {p | s p.1 ≤ s p.2} =
      ∫ x, tpr μ R s (s x) ∂μ[|Rᶜ] := by
    rw [measureReal_def, Measure.prod_apply hS, ← integral_toReal
      (measurable_measure_prodMk_left hS).aemeasurable (.of_forall fun x => measure_lt_top _ _)]
    rfl
  rw [h1, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← map_accept_eq hs hna, integral_map hm.aemeasurable (by rwa [map_accept_eq hs hna])]
  exact integral_congr_ae ((roc_fpr_ae hs hRc hna).mono fun x hx => hx.symm)

/-! ## Best of `N` -/

/-- The mass of a set in a product, one slice at a time. -/
public theorem prod_real (μ : Measure α) {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] {S : Set (α × β)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ x, ν.real (Prod.mk x ⁻¹' S) ∂μ := by
  rw [measureReal_def, Measure.prod_apply hS, ← integral_toReal
    (measurable_measure_prodMk_left hS).aemeasurable (.of_forall fun x => measure_lt_top _ _)]
  rfl

/-- The event that draw `i` is wrong and strictly outscores every other draw. -/
private def alone (R : Set α) (s : α → ℝ) {n : ℕ} (i : Fin (n + 1)) : Set (Fin (n + 1) → α) :=
  {v | v i ∈ Rᶜ ∧ ∀ j, s (v (i.succAbove j)) < s (v i)}

private theorem alone_prod_measurable (hR : MeasurableSet R) (hs : Measurable s) (n : ℕ) :
    MeasurableSet {p : α × (Fin n → α) | p.1 ∈ Rᶜ ∧ ∀ j, s (p.2 j) < s p.1} := by
  refine (measurable_fst hR.compl).inter ?_
  have : {p : α × (Fin n → α) | ∀ j, s (p.2 j) < s p.1} =
      ⋂ j, {p | s (p.2 j) < s p.1} := by ext; simp
  change MeasurableSet {p : α × (Fin n → α) | ∀ j, s (p.2 j) < s p.1}
  rw [this]
  exact MeasurableSet.iInter fun j => measurableSet_lt
    (hs.comp ((measurable_pi_apply j).comp measurable_snd)) (hs.comp measurable_fst)

private theorem alone_real [IsProbabilityMeasure μ] (hR : MeasurableSet R) (hs : Measurable s)
    {n : ℕ} (i : Fin (n + 1)) :
    (draws μ (n + 1)).real (alone R s i) =
      ∫ x in Rᶜ, μ.real {y | s y < s x} ^ n ∂μ := by
  have hS := alone_prod_measurable hR hs n
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
  have h1 : alone R s i = MeasurableEquiv.piFinSuccAbove (fun _ => α) i ⁻¹'
      {p : α × (Fin n → α) | p.1 ∈ Rᶜ ∧ ∀ j, s (p.2 j) < s p.1} := rfl
  rw [h1, draws, hp.measureReal_preimage hS.nullMeasurableSet]
  have h2 := prod_real μ (draws μ n) hS
  rw [draws] at h2
  rw [h2, ← integral_indicator hR.compl]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ Rᶜ
  · have h3 : Prod.mk x ⁻¹' {p : α × (Fin n → α) | p.1 ∈ Rᶜ ∧ ∀ j, s (p.2 j) < s p.1} =
        {w | ∀ j, w j ∈ {y | s y < s x}} := by ext w; simpa using fun _ => hx
    simp only [indicator_of_mem hx]
    rw [h3]
    exact draws_forall_mem μ n _
  · have h3 : Prod.mk x ⁻¹' {p : α × (Fin n → α) | p.1 ∈ Rᶜ ∧ ∀ j, s (p.2 j) < s p.1} = ∅ := by
      ext w; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hx h.1
    simp only [indicator_of_notMem hx]
    rw [h3, measureReal_empty]

/-- A wrong draw ties another draw with probability zero. -/
public theorem tie_null [IsProbabilityMeasure μ] (hR : MeasurableSet R) (hs : Measurable s)
    (hna : ∀ c, μ (Rᶜ ∩ s ⁻¹' {c}) = 0) {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    draws μ (n + 1) {v | v i ∈ Rᶜ ∧ s (v i) = s (v (i.succAbove j))} = 0 := by
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
  have hS : MeasurableSet {p : α × (Fin n → α) | p.1 ∈ Rᶜ ∧ s p.1 = s (p.2 j)} :=
    (measurable_fst hR.compl).inter (measurableSet_eq_fun (hs.comp measurable_fst)
      (hs.comp ((measurable_pi_apply j).comp measurable_snd)))
  have h1 : {v : Fin (n + 1) → α | v i ∈ Rᶜ ∧ s (v i) = s (v (i.succAbove j))} =
      MeasurableEquiv.piFinSuccAbove (fun _ => α) i ⁻¹'
        {p : α × (Fin n → α) | p.1 ∈ Rᶜ ∧ s p.1 = s (p.2 j)} := rfl
  rw [h1, draws, hp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm hS]
  refine (lintegral_congr fun w => ?_).trans lintegral_zero
  exact hna (s (w j))

private theorem alone_measurable (hR : MeasurableSet R) (hs : Measurable s) {n : ℕ}
    (i : Fin (n + 1)) : MeasurableSet (alone R s i) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => α) i).measurable (alone_prod_measurable hR hs n)

private theorem wrong_ae_eq [IsProbabilityMeasure μ] (hR : MeasurableSet R) (hs : Measurable s)
    (hna : ∀ c, μ (Rᶜ ∩ s ⁻¹' {c}) = 0) {n : ℕ} {sel : (Fin (n + 1) → α) → Fin (n + 1)}
    (hsel : KeepsBest s sel) :
    ({v | v (sel v) ∈ Rᶜ} : Set (Fin (n + 1) → α)) =ᵐ[draws μ (n + 1)] ⋃ i, alone R s i := by
  have hsub : ⋃ i, alone R s i ⊆ {v : Fin (n + 1) → α | v (sel v) ∈ Rᶜ} := by
    refine iUnion_subset fun i v hv => ?_
    have : sel v = i := by
      by_contra h
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h
      have := hv.2 j
      rw [hj] at this
      exact this.not_ge (hsel v i)
    rw [mem_ofPred_eq, this]; exact hv.1
  have hdiff : {v : Fin (n + 1) → α | v (sel v) ∈ Rᶜ} \ ⋃ i, alone R s i ⊆
      ⋃ i : Fin (n + 1), ⋃ j : Fin n, {v | v i ∈ Rᶜ ∧ s (v i) = s (v (i.succAbove j))} := by
    rintro v ⟨hv, hnot⟩
    have h1 : v ∉ alone R s (sel v) := fun h => hnot (mem_iUnion.2 ⟨_, h⟩)
    have h2 : ∃ j, s (v (sel v)) ≤ s (v ((sel v).succAbove j)) := by
      by_contra! h; exact h1 ⟨hv, h⟩
    obtain ⟨j, hj⟩ := h2
    exact mem_iUnion.2 ⟨sel v, mem_iUnion.2 ⟨j, hv, le_antisymm hj (hsel v _)⟩⟩
  have hnull : draws μ (n + 1) ({v | v (sel v) ∈ Rᶜ} \ ⋃ i, alone R s i) = 0 :=
    measure_mono_null hdiff (measure_iUnion_null fun i => measure_iUnion_null fun j =>
      tie_null hR hs hna i j)
  exact (ae_le_set.2 hnull).antisymm (LE.le.eventuallyLE hsub)

/-- **The kept answer is wrong with probability `N` times the chance that a wrong
answer outscores `N - 1` others.** -/
public theorem bestOfN_wrong [IsProbabilityMeasure μ] (hR : MeasurableSet R) (hs : Measurable s)
    (hna : ∀ c, μ (Rᶜ ∩ s ⁻¹' {c}) = 0) {n : ℕ} {sel : (Fin (n + 1) → α) → Fin (n + 1)}
    (hsel : KeepsBest s sel) :
    (draws μ (n + 1)).real {v | v (sel v) ∈ Rᶜ} =
      (n + 1) * ∫ x in Rᶜ, μ.real {y | s y < s x} ^ n ∂μ := by
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin (n + 1) => alone R s i) := by
    intro i k hik
    refine Set.disjoint_left.2 fun v hi hk => ?_
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hik.symm
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hik
    have h1 := hi.2 j
    have h2 := hk.2 l
    rw [hj] at h1; rw [hl] at h2
    exact h1.not_gt h2
  rw [measureReal_congr (wrong_ae_eq hR hs hna hsel),
    measureReal_iUnion_fintype hdisj (alone_measurable hR hs)]
  simp_rw [alone_real hR hs]
  simp

/-- **Best-of-`N` accuracy from the ROC curve** (print's Proposition 4). It is
enough that the scores of *wrong* answers have no atom; right answers may tie. -/
public theorem bestOfN_eq_bonAcc [IsProbabilityMeasure μ] (hR : MeasurableSet R) (hs : Measurable s)
    (hR0 : μ R ≠ 0) (hRc : μ Rᶜ ≠ 0) (hna : ∀ c, μ (Rᶜ ∩ s ⁻¹' {c}) = 0) {N : ℕ} (hN : 1 ≤ N)
    {sel : (Fin N → α) → Fin N} (hsel : KeepsBest s sel) :
    (draws μ N).real {v | v (sel v) ∈ R} = bonAcc (μ.real R) (roc μ R s) N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hna' : ∀ c, μ[|Rᶜ] (s ⁻¹' {c}) = 0 := fun c => by
    rw [cond_apply hR.compl, hna, mul_zero]
  have hc : ∫ x in Rᶜ, μ.real {y | s y < s x} ^ n ∂μ =
      μ.real Rᶜ * ∫ x, μ.real {y | s y < s x} ^ n ∂μ[|Rᶜ] := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def, mul_inv_cancel_left₀]
    simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using hRc
  have hw := bestOfN_wrong hR hs hna hsel
  rw [hc, integral_below hR hR0 hRc hs hna', probReal_compl_eq_one_sub hR] at hw
  have hnull : NullMeasurableSet {v : Fin (n + 1) → α | v (sel v) ∈ Rᶜ} (draws μ (n + 1)) :=
    (MeasurableSet.iUnion (alone_measurable hR hs)).nullMeasurableSet.congr
      (wrong_ae_eq hR hs hna hsel).symm
  have hsum : (draws μ (n + 1)).real {v | v (sel v) ∈ R} =
      1 - (draws μ (n + 1)).real {v | v (sel v) ∈ Rᶜ} := by
    have h : {v : Fin (n + 1) → α | v (sel v) ∈ R} = {v | v (sel v) ∈ Rᶜ}ᶜ := by ext; simp
    rw [h, probReal_compl_eq_one_sub₀ hnull]
  rw [hw] at hsum
  simp only [bonAcc, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  push_cast
  linarith

/-- **At a step-shaped ROC curve the accuracy is the formula of `BestOfN`.** For the curve that
is `0` below the false positive rate `δ / (1 - P)` and `1` above it, `bonAcc` is `success P δ`.
That is the curve to expect when a share `δ` of the answers is wrong and outscores every right
one. -/
public theorem bonAcc_step {P δ : ℝ} (hP00 : 0 ≤ P) (hP : P < 1) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 - P) {N : ℕ}
    (hN : 1 ≤ N) :
    bonAcc P (fun F => if F < δ / (1 - P) then 0 else 1) N = success P δ N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hq : 0 < 1 - P := sub_pos.2 hP
  set c := δ / (1 - P) with hc
  have hcδ : (1 - P) * c = δ := by rw [hc]; field_simp
  have hc0 : 0 ≤ c := div_nonneg h0 hq.le
  have hc1 : c ≤ 1 := (div_le_one₀ hq).2 h1
  have e1 : EqOn (fun F => reject P (fun F => if F < c then 0 else 1) F ^ n)
      (fun F => (1 - (1 - P) * (F - 0)) ^ n) (Ioo 0 c) := fun F hF => by
    simp only [reject, if_pos hF.2]; ring
  have e2 : EqOn (fun F => reject P (fun F => if F < c then 0 else 1) F ^ n)
      (fun F => (1 - P - δ - (1 - P) * (F - c)) ^ n) (Icc c 1) := fun F hF => by
    simp only [reject, if_neg hF.1.not_gt]; congr 1; linarith
  have hT : IsRocCurve fun F : ℝ => if F < c then (0 : ℝ) else 1 := by
    refine ⟨fun x _ y _ hxy => ?_, ?_, if_neg hc1.not_gt⟩
    · split_ifs with h2 h3
      · exact le_rfl
      · exact zero_le_one
      · linarith
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact zero_le_one
  have hI : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, IntervalIntegrable
      (fun F => reject P (fun F => if F < c then 0 else 1) F ^ n) volume a b := fun a ha b hb =>
    reject_pow_intervalIntegrable hT hP00 hP.le n ha hb
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have s1 := integral_affine_pow (a := 0) (b := c) (X := 1) hq.ne' n
  have s2 := integral_affine_pow (a := c) (b := 1) (X := 1 - P - δ) hq.ne' n
  have e3 : 1 - P - δ - (1 - P) * (1 - c) = 0 := by linarith
  rw [sub_zero, hcδ, one_pow] at s1
  rw [e3, zero_pow (Nat.succ_ne_zero n), sub_zero] at s2
  have g1 := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) hc0 e1
  have g2 := intervalIntegral.integral_congr (μ := volume) (a := c) (b := 1)
    (e2.mono (uIcc_of_le hc1).le)
  rw [bonAcc, Nat.add_sub_cancel, ← intervalIntegral.integral_add_adjacent_intervals
      (hI 0 (left_mem_Icc.2 zero_le_one) c ⟨hc0, hc1⟩)
      (hI c ⟨hc0, hc1⟩ 1 (right_mem_Icc.2 zero_le_one)),
    g1, g2, mul_assoc, mul_add, s1, s2, success]
  have := hq.ne'
  field_simp
  ring

end AISafetyAtlas.Goodhart.TestTimeScaling

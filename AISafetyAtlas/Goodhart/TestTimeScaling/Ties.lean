module

public import AISafetyAtlas.Goodhart.TestTimeScaling.Roc
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Scores with ties, broken at random

A score with finitely many values ties often, and `Roc` does not cover it. Print's
Appendix D adds independent noise, uniform on `(-ε/2, ε/2)`, where distinct scores
differ by at least `ε`.

* `bestOfN_smooth` -- the noise changes no accuracy: best of `N` under the smoothed
  score is right as often as under the score itself with ties broken at random.
* `bonShare_eq_bonAcc` -- so print's equation (10) holds for the score with ties, at
  the curve of the smoothed score.
* `roc_smooth` -- that curve joins the corners of the original one by straight lines.
* `smooth_absolutelyContinuous` -- the smoothed score has a density.
* `constant_score_roc` -- the smoothing is needed. At the curve of Definition 1 in
  the ICLR text, a step function here, equation (10) gives a wrong value.

arXiv v3 of the paper takes another way: its Definition 1 lets a threshold accept
tied answers at random, which joins the corners of the curve in the same manner.
-/

open Filter MeasureTheory ProbabilityTheory Set AISafetyAtlas.Goodhart.BestOfN
open scoped Topology ENNReal

namespace AISafetyAtlas.Goodhart.TestTimeScaling

universe u

variable {α : Type u} [MeasurableSpace α]

/-- Uniform noise on `(-1, 1)`. -/
@[expose] public noncomputable def noise : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • volume.restrict (Ioo (-1) 1)

public instance : IsProbabilityMeasure noise := by
  constructor
  rw [noise, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, smul_eq_mul,
    show (1 : ℝ) - -1 = 2 by norm_num, ENNReal.ofReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

public instance : NullSingletonClass noise := ⟨fun x => by simp [noise]⟩

public theorem noise_ae : ∀ᵐ ξ ∂noise, ξ ∈ Ioo (-1 : ℝ) 1 := by
  unfold noise
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _

/-- The indices of highest score among the draws. -/
@[expose] public noncomputable def top {n : ℕ} (b : Fin n → ℝ) : Finset (Fin n) :=
  open Classical in Finset.univ.filter fun i => ∀ j, b j ≤ b i

public theorem mem_top {n : ℕ} {b : Fin n → ℝ} {i : Fin n} : i ∈ top b ↔ ∀ j, b j ≤ b i := by
  simp [top]

/-- **Best-of-`N` accuracy with ties broken uniformly at random**: the expected
share of right answers among the draws of highest score. -/
@[expose] public noncomputable def bonShare (μ : Measure α) (R : Set α) (s : α → ℝ) (N : ℕ) : ℝ :=
  ∫ v, ∑ i ∈ top (s ∘ v), R.indicator (fun _ => ((top (s ∘ v)).card : ℝ)⁻¹) (v i) ∂draws μ N

/-! ### Which of several tied draws the noise picks -/

/-- With noise `ξ` added, draw `i` strictly outscores all others. -/
private def wins {n : ℕ} (ε : ℝ) (b : Fin n → ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  {ξ | ∀ j ≠ i, b j + ε / 2 * ξ j < b i + ε / 2 * ξ i}

private theorem wins_measurable {n : ℕ} (ε : ℝ) (b : Fin n → ℝ) (i : Fin n) :
    MeasurableSet (wins ε b i) := by
  have : wins ε b i = ⋂ j, ⋂ (_ : j ≠ i), {ξ | b j + ε / 2 * ξ j < b i + ε / 2 * ξ i} := by
    ext; simp [wins]
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (by fun_prop) (by fun_prop)

private theorem wins_swap {n : ℕ} (ε : ℝ) (b : Fin n → ℝ) {i k : Fin n} (h : b i = b k) :
    (draws noise n).real (wins ε b i) = (draws noise n).real (wins ε b k) := by
  have hp : MeasurePreserving (fun ξ : Fin n → ℝ => ξ ∘ Equiv.swap i k) (draws noise n)
      (draws noise n) := by
    refine ⟨by fun_prop, (Measure.pi_eq fun A hA => ?_).symm⟩
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hA)]
    have : (fun ξ : Fin n → ℝ => ξ ∘ Equiv.swap i k) ⁻¹' univ.pi A =
        univ.pi fun j => A (Equiv.swap i k j) := by
      ext ξ
      simp only [mem_preimage, mem_univ_pi, Function.comp]
      exact ⟨fun H j => by simpa using H (Equiv.swap i k j),
        fun H j => by simpa using H (Equiv.swap i k j)⟩
    rw [this, draws, Measure.pi_pi]
    exact Equiv.prod_comp (Equiv.swap i k) fun j => noise (A j)
  rw [← hp.measureReal_preimage (wins_measurable ε b k).nullMeasurableSet]
  congr 1
  have hb : ∀ j, b (Equiv.swap i k j) = b j := fun j => by
    rcases eq_or_ne j i with rfl | h1
    · simp [h]
    rcases eq_or_ne j k with rfl | h2
    · simp [h]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  ext ξ
  simp only [wins, mem_ofPred_eq, mem_preimage, Function.comp, Equiv.swap_apply_right]
  constructor
  · intro H j hj
    have := H (Equiv.swap i k j) (fun h' => hj (by
      simpa using Equiv.swap_apply_eq_iff.1 h'))
    rwa [hb, h] at this
  · intro H j hj
    have := H (Equiv.swap i k j) (fun h' => hj (by
      simpa using Equiv.swap_apply_eq_iff.1 h'))
    rwa [hb, Equiv.swap_apply_self, ← h] at this

private theorem wins_null {n : ℕ} {ε : ℝ} (hε : 0 < ε) {b : Fin n → ℝ}
    (hgap : ∀ i j, b i < b j → b i + ε ≤ b j) {i : Fin n} (hi : i ∉ top b) :
    (draws noise n).real (wins ε b i) = 0 := by
  rw [mem_top] at hi
  push Not at hi
  obtain ⟨j, hj⟩ := hi
  have hae : ∀ᵐ ξ ∂draws noise n, ∀ l, ξ l ∈ Ioo (-1 : ℝ) 1 := by
    refine ae_all_iff.2 fun l => ?_
    exact (measurePreserving_eval (fun _ : Fin n => noise) l).quasiMeasurePreserving.ae noise_ae
  rw [measureReal_def, measure_eq_zero_iff_ae_notMem.2 ?_, ENNReal.toReal_zero]
  filter_upwards [hae] with ξ hξ hw
  have h1 := hw j (by rintro rfl; exact lt_irrefl _ hj)
  have h2 := hgap i j hj
  nlinarith [(hξ i).2, (hξ j).1]

private theorem wins_sum {n : ℕ} {ε : ℝ} (hε : 0 < ε) (b : Fin (n + 1) → ℝ) :
    ∑ i, (draws noise (n + 1)).real (wins ε b i) = 1 := by
  have hdisj : Pairwise (Function.onFun Disjoint fun i => wins ε b i) := fun i k hik =>
    Set.disjoint_left.2 fun ξ h1 h2 => (h1 k hik.symm).not_gt (h2 i hik)
  rw [← measureReal_iUnion_fintype hdisj (wins_measurable ε b)]
  have hnull : draws noise (n + 1) (⋃ i, wins ε b i)ᶜ = 0 := by
    have hsub : (⋃ i, wins ε b i)ᶜ ⊆ ⋃ i : Fin (n + 1), ⋃ j : Fin n,
        {ξ | ξ i = (b (i.succAbove j) - b i) / (ε / 2) + ξ (i.succAbove j)} := by
      intro ξ hξ
      obtain ⟨i, hi⟩ := Finite.exists_max fun j => b j + ε / 2 * ξ j
      have h1 : ξ ∉ wins ε b i := fun h => hξ (mem_iUnion.2 ⟨i, h⟩)
      simp only [wins, mem_ofPred_eq, not_forall, not_lt] at h1
      obtain ⟨k, hk, hle⟩ := h1
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, ?_⟩⟩
      have := le_antisymm hle (hi _)
      simp only [mem_ofPred_eq]
      field_simp
      linarith
    refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun j => ?_)
    have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => noise) i
    have hS : MeasurableSet {p : ℝ × (Fin n → ℝ) |
        p.1 = (b (i.succAbove j) - b i) / (ε / 2) + p.2 j} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have h1 : {ξ : Fin (n + 1) → ℝ | ξ i = (b (i.succAbove j) - b i) / (ε / 2) +
        ξ (i.succAbove j)} = MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i ⁻¹'
        {p : ℝ × (Fin n → ℝ) | p.1 = (b (i.succAbove j) - b i) / (ε / 2) + p.2 j} := rfl
    rw [h1, draws, hp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm hS]
    refine (lintegral_congr fun w => ?_).trans lintegral_zero
    have h2 : (fun x : ℝ => (x, w)) ⁻¹' {p : ℝ × (Fin n → ℝ) |
        p.1 = (b (i.succAbove j) - b i) / (ε / 2) + p.2 j} =
        {(b (i.succAbove j) - b i) / (ε / 2) + w j} := by ext; simp
    rw [h2, measure_singleton]
  have h := probReal_compl_eq_one_sub (μ := draws noise (n + 1))
    (MeasurableSet.iUnion (wins_measurable ε b))
  rw [measureReal_def, hnull, ENNReal.toReal_zero] at h
  linarith

/-- **The noise picks each of the tied draws with equal probability.** -/
private theorem wins_real {n : ℕ} {ε : ℝ} (hε : 0 < ε) {b : Fin (n + 1) → ℝ}
    (hgap : ∀ i j, b i < b j → b i + ε ≤ b j) {i : Fin (n + 1)} (hi : i ∈ top b) :
    (draws noise (n + 1)).real (wins ε b i) = ((top b).card : ℝ)⁻¹ := by
  have h := wins_sum hε b
  rw [← Finset.sum_subset (Finset.subset_univ (top b)) fun k _ hk => wins_null hε hgap hk,
    Finset.sum_congr rfl fun k hk => (wins_swap ε b (le_antisymm (mem_top.1 hi k)
      (mem_top.1 hk i))), Finset.sum_const, nsmul_eq_mul] at h
  exact eq_inv_of_mul_eq_one_right h


/-- **The smoothed score** (print's Definition 3): the score plus noise too small
to reorder distinct values. -/
@[expose] public noncomputable def smooth (s : α → ℝ) (ε : ℝ) (p : α × ℝ) : ℝ := s p.1 + ε / 2 * p.2

public theorem smooth_measurable {s : α → ℝ} (hs : Measurable s) (ε : ℝ) :
    Measurable (smooth s ε) := by unfold smooth; fun_prop

/-- **The smoothed score has a density** (print's Definition 3). -/
public theorem smooth_absolutelyContinuous (μ : Measure α) [SFinite μ] {s : α → ℝ}
    (hs : Measurable s) {ε : ℝ} (hε : 0 < ε) : (μ.prod noise).map (smooth s ε) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.map_apply (smooth_measurable hs ε) hA,
    Measure.measure_prod_null (smooth_measurable hs ε hA)]
  refine .of_forall fun x => ?_
  have hac : noise ≪ (volume : Measure ℝ) := by
    unfold noise
    exact Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  refine hac ?_
  have e : Prod.mk x ⁻¹' (smooth s ε ⁻¹' A) =
      (fun ξ : ℝ => ε / 2 * ξ) ⁻¹' ((fun y => s x + y) ⁻¹' A) := rfl
  rw [e, Real.volume_preimage_mul_left (by positivity), measure_preimage_add, h0, mul_zero]

private theorem winsProd_measurable {s : α → ℝ} (hs : Measurable s) (ε : ℝ) {n : ℕ} (i : Fin n) :
    MeasurableSet {p : (Fin n → α) × (Fin n → ℝ) | p.2 ∈ wins ε (s ∘ p.1) i} := by
  have : {p : (Fin n → α) × (Fin n → ℝ) | p.2 ∈ wins ε (s ∘ p.1) i} =
      ⋂ j, ⋂ (_ : j ≠ i), {p | s (p.1 j) + ε / 2 * p.2 j < s (p.1 i) + ε / 2 * p.2 i} := by
    ext; simp [wins]
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (by fun_prop) (by fun_prop)

/-- **Smoothing changes nothing but the ties.** Best of `N` under the smoothed
score is right exactly as often as best of `N` under the score itself with ties
broken uniformly at random. -/
public theorem bestOfN_smooth (μ : Measure α) [IsProbabilityMeasure μ] {R : Set α}
    (hR : MeasurableSet R) {s : α → ℝ} (hs : Measurable s) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ x y, s x < s y → s x + ε ≤ s y) {n : ℕ}
    {sel : (Fin (n + 1) → α × ℝ) → Fin (n + 1)} (hsel : KeepsBest (smooth s ε) sel) :
    (draws (μ.prod noise) (n + 1)).real {v | v (sel v) ∈ R ×ˢ univ} = bonShare μ R s (n + 1) := by
  let W : Fin (n + 1) → Set ((Fin (n + 1) → α) × (Fin (n + 1) → ℝ)) := fun i =>
    {p | p.1 i ∈ R} ∩ {p | p.2 ∈ wins ε (s ∘ p.1) i}
  have hW : ∀ i, MeasurableSet (W i) := fun i =>
    (((measurable_pi_apply i).comp measurable_fst) hR).inter (winsProd_measurable hs ε i)
  have hp := measurePreserving_arrowProdEquivProdArrow α ℝ (Fin (n + 1)) (fun _ => μ)
    (fun _ => noise)
  set Φ := MeasurableEquiv.arrowProdEquivProdArrow α ℝ (Fin (n + 1)) with hΦ
  -- almost surely some draw wins outright
  have hex : ∀ᵐ p ∂(draws μ (n + 1)).prod (draws noise (n + 1)), ∃ i, p.2 ∈ wins ε (s ∘ p.1) i := by
    have hm : MeasurableSet (⋃ i, {p : (Fin (n + 1) → α) × (Fin (n + 1) → ℝ) |
        p.2 ∈ wins ε (s ∘ p.1) i}) := MeasurableSet.iUnion (winsProd_measurable hs ε)
    have h0 : ((draws μ (n + 1)).prod (draws noise (n + 1)))
        (⋃ i, {p : (Fin (n + 1) → α) × (Fin (n + 1) → ℝ) | p.2 ∈ wins ε (s ∘ p.1) i})ᶜ = 0 := by
      rw [Measure.measure_prod_null hm.compl]
      refine .of_forall fun x => ?_
      have hdisj : Pairwise (Function.onFun Disjoint fun i => wins ε (s ∘ x) i) :=
        fun i k hik => Set.disjoint_left.2 fun ξ h1 h2 => (h1 k hik.symm).not_gt (h2 i hik)
      have h1 := wins_sum hε (s ∘ x)
      rw [← measureReal_iUnion_fintype hdisj (wins_measurable ε _)] at h1
      have h2 : Prod.mk x ⁻¹' (⋃ i, {p : (Fin (n + 1) → α) × (Fin (n + 1) → ℝ) |
          p.2 ∈ wins ε (s ∘ p.1) i})ᶜ = (⋃ i, wins ε (s ∘ x) i)ᶜ := by ext; simp
      simp only [Pi.zero_apply]
      rw [h2, prob_compl_eq_zero_iff (MeasurableSet.iUnion (wins_measurable ε _))]
      rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at h1
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp'
    simpa using hp'
  have hae : ({v | v (sel v) ∈ R ×ˢ univ} : Set (Fin (n + 1) → α × ℝ))
      =ᵐ[draws (μ.prod noise) (n + 1)] Φ ⁻¹' ⋃ i, W i := by
    have h1 := hp.quasiMeasurePreserving.ae hex
    filter_upwards [h1] with v ⟨i, hi⟩
    have hsv : sel v = i := by
      by_contra h
      exact (hi (sel v) h).not_ge (hsel v i)
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have h2 : v (sel v) ∈ R ×ˢ (univ : Set ℝ) := h
      rw [hsv] at h2
      exact mem_iUnion.2 ⟨i, h2.1, hi⟩
    · obtain ⟨k, hk, hk2⟩ := mem_iUnion.1 h
      have : k = i := by
        by_contra hne
        exact (hi k hne).not_gt (hk2 i (Ne.symm hne))
      subst this
      change v (sel v) ∈ R ×ˢ (univ : Set ℝ)
      rw [hsv]; exact ⟨hk, mem_univ _⟩
  have hdisj : Pairwise (Function.onFun Disjoint W) := fun i k hik =>
    Set.disjoint_left.2 fun p h1 h2 => (h1.2 k hik.symm).not_gt (h2.2 i hik)
  have hW' : (draws (μ.prod noise) (n + 1)).real (Φ ⁻¹' ⋃ i, W i) =
      ((draws μ (n + 1)).prod (draws noise (n + 1))).real (⋃ i, W i) :=
    hp.measureReal_preimage (MeasurableSet.iUnion hW).nullMeasurableSet
  rw [measureReal_congr hae, hW', measureReal_iUnion_fintype hdisj hW]
  simp_rw [fun i => prod_real (draws μ (n + 1)) (draws noise (n + 1)) (hW i)]
  rw [← integral_finsetSum _ fun i _ => Measure.integrable_measure_prodMk_left (hW i)
    (measure_ne_top _ _), bonShare]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [← Finset.sum_subset (Finset.subset_univ (top (s ∘ x)))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hx : x i ∈ R
    · rw [indicator_of_mem hx, ← wins_real (b := s ∘ x) hε (fun j k h => hgap _ _ h) hi]
      congr 1
      ext ξ; simp [W, hx]
    · rw [indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' W i = ∅ := by ext ξ; simp [W, hx]
      rw [this, measureReal_empty]
  · intro i _ hi
    refine le_antisymm ?_ measureReal_nonneg
    rw [← wins_null hε (fun j k h => hgap (x j) (x k) h) hi]
    exact measureReal_mono fun ξ h => h.2

private theorem prod_univ_real (μ : Measure α) [IsProbabilityMeasure μ] (R : Set α) :
    (μ.prod noise).real (R ×ˢ univ) = μ.real R := by
  rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]

/-- **Best-of-`N` accuracy from the ROC curve, for scores with ties** (print's
Proposition 4 and Appendix D). Distinct scores differ by at least `ε`; ties are
broken uniformly at random; the ROC curve is that of the smoothed score. -/
public theorem bonShare_eq_bonAcc (μ : Measure α) [IsProbabilityMeasure μ] {R : Set α}
    (hR : MeasurableSet R) (hR0 : μ R ≠ 0) (hRc : μ Rᶜ ≠ 0) {s : α → ℝ} (hs : Measurable s)
    {ε : ℝ} (hε : 0 < ε) (hgap : ∀ x y, s x < s y → s x + ε ≤ s y) {N : ℕ} (hN : 1 ≤ N) :
    bonShare μ R s N =
      bonAcc (μ.real R) (roc (μ.prod noise) (R ×ˢ univ) (smooth s ε)) N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  choose sel hsel using fun v : Fin (n + 1) → α × ℝ =>
    Finite.exists_max fun i => smooth s ε (v i)
  have hc : (R ×ˢ (univ : Set ℝ))ᶜ = Rᶜ ×ˢ univ := by ext; simp
  rw [← bestOfN_smooth μ hR hs hε hgap (sel := sel) hsel, ← prod_univ_real μ R]
  refine bestOfN_eq_bonAcc (hR.prod .univ) (smooth_measurable hs ε) ?_ ?_ (fun c => ?_)
    (by omega) hsel
  · rwa [Measure.prod_prod, measure_univ, mul_one]
  · rwa [hc, Measure.prod_prod, measure_univ, mul_one]
  · refine measure_mono_null inter_subset_right ?_
    rw [Measure.measure_prod_null (smooth_measurable hs ε (measurableSet_singleton c))]
    refine .of_forall fun x => ?_
    have : Prod.mk x ⁻¹' (smooth s ε ⁻¹' {c}) = {(c - s x) / (ε / 2)} := by
      ext ξ
      simp only [mem_preimage, smooth, mem_singleton_iff]
      constructor
      · rintro rfl; field_simp; ring
      · rintro rfl; field_simp; ring
    change noise (Prod.mk x ⁻¹' (smooth s ε ⁻¹' {c})) = 0
    rw [this, measure_singleton]

/-! ### The smoothed ROC curve joins the corners of the original one -/

private theorem noise_Ici {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    noise.real {ξ | r ≤ ξ} = (1 - r) / 2 := by
  have h : {ξ : ℝ | r ≤ ξ} =ᵐ[noise] Ioi r := by
    have : ∀ᵐ ξ ∂noise, ξ ≠ r := by rw [ae_iff]; simp
    filter_upwards [this] with ξ hξ
    exact propext ⟨fun h => lt_of_le_of_ne h (Ne.symm hξ), le_of_lt⟩
  have h2 : Ioi r ∩ Ioo (-1) 1 = Ioo r 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hr.1.trans_lt h.1, h.2⟩⟩
  rw [measureReal_congr h, measureReal_def, noise, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Ioi, h2, Real.volume_Ioo, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hr.2]), ENNReal.toReal_inv]
  simp; ring

/-- At a threshold inside the noise around the score `c`, the smoothed score
accepts the answers above `c`, and those at `c` with probability `(1 - r) / 2`. -/
public theorem accept_smooth (ν : Measure α) [IsProbabilityMeasure ν] {s : α → ℝ}
    (hs : Measurable s) {ε : ℝ} (hε : 0 < ε) {c : ℝ} (hlo : ∀ x, s x < c → s x + ε ≤ c)
    (hhi : ∀ x, c < s x → c + ε ≤ s x) {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    accept (ν.prod noise) (smooth s ε) (c + ε / 2 * r) =
      (1 - r) / 2 * ν.real {x | c ≤ s x} + (1 - (1 - r) / 2) * ν.real {x | c < s x} := by
  have hae : ({p | c + ε / 2 * r ≤ smooth s ε p} : Set (α × ℝ)) =ᵐ[ν.prod noise]
      ({x | c < s x} ×ˢ univ ∪ {x | s x = c} ×ˢ {ξ | r ≤ ξ} : Set (α × ℝ)) := by
    have hξ : ∀ᵐ p ∂ν.prod noise, p.2 ∈ Ioo (-1 : ℝ) 1 :=
      (measurePreserving_snd (μ := ν) (ν := noise)).quasiMeasurePreserving.ae noise_ae
    filter_upwards [hξ] with ⟨x, ξ⟩ hx
    refine propext ?_
    change c + ε / 2 * r ≤ s x + ε / 2 * ξ ↔ (c < s x ∧ True) ∨ (s x = c ∧ r ≤ ξ)
    simp only at hx
    rcases lt_trichotomy (s x) c with h | h | h
    · have := hlo x h
      constructor
      · intro h'; nlinarith [hx.2, hr.1]
      · rintro (h' | h')
        · exact absurd h'.1 h.not_gt
        · exact absurd h'.1 h.ne
    · constructor
      · intro h'
        refine Or.inr ⟨h, ?_⟩
        rw [h, add_le_add_iff_left] at h'
        exact le_of_mul_le_mul_left h' (by linarith)
      · rintro (h' | h')
        · exact absurd h (ne_of_gt h'.1)
        · rw [h]; gcongr; exact h'.2
    · have := hhi x h
      exact ⟨fun _ => Or.inl ⟨h, trivial⟩, fun _ => by nlinarith [hx.1, hr.2]⟩
  have hm1 : MeasurableSet {x | c < s x} := measurableSet_lt measurable_const hs
  have hm2 : MeasurableSet {x | s x = c} := hs (measurableSet_singleton c)
  have hdisj : Disjoint ({x | c < s x} ×ˢ (univ : Set ℝ)) ({x | s x = c} ×ˢ {ξ | r ≤ ξ}) :=
    Set.disjoint_left.2 fun p h1 h2 => (ne_of_gt h1.1) h2.1
  have hsplit : ν.real {x | c ≤ s x} = ν.real {x | c < s x} + ν.real {x | s x = c} := by
    have hd : Disjoint {x | c < s x} {x | s x = c} :=
      Set.disjoint_left.2 fun x h1 h2 => (ne_of_gt h1) h2
    have hu : {x | c ≤ s x} = {x | c < s x} ∪ {x | s x = c} := by
      ext x
      change c ≤ s x ↔ c < s x ∨ s x = c
      rw [le_iff_lt_or_eq, eq_comm (a := c)]
    rw [hu, measureReal_union hd hm2]
  rw [accept, measureReal_congr hae, measureReal_union hdisj (hm2.prod measurableSet_Ici),
    measureReal_prod_prod, measureReal_prod_prod, noise_Ici hr, probReal_univ, hsplit]
  ring


private theorem cond_prod_noise (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) :
    (μ.prod noise)[|A ×ˢ univ] = (μ[|A]).prod noise := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_smul_left,
    Measure.prod_prod, measure_univ, mul_one]
  congr 1
  nth_rw 2 [← Measure.restrict_univ (μ := noise)]
  rw [Measure.prod_restrict]

/-- **The curve of the smoothed score is linear between neighbouring corners**
(print's Appendix D). Accept the answers that score above `c`, and those that score
exactly `c` with probability `q`: the curve of the smoothed score passes through that
point. So it joins the corner for `c` to the corner for the next score by a straight
line, whenever some wrong answer scores `c`. -/
public theorem roc_smooth (μ : Measure α) [IsProbabilityMeasure μ] {R : Set α}
    (hR0 : μ R ≠ 0) (hRc : μ Rᶜ ≠ 0) {s : α → ℝ} (hs : Measurable s) {ε : ℝ} (hε : 0 < ε) {c : ℝ}
    (hlo : ∀ x, s x < c → s x + ε ≤ c) (hhi : ∀ x, c < s x → c + ε ≤ s x)
    (hc : (μ[|Rᶜ]).real {x | c < s x} < (μ[|Rᶜ]).real {x | c ≤ s x}) {q : ℝ}
    (hq : q ∈ Ico (0 : ℝ) 1) :
    roc (μ.prod noise) (R ×ˢ univ) (smooth s ε)
        (q * (μ[|Rᶜ]).real {x | c ≤ s x} + (1 - q) * (μ[|Rᶜ]).real {x | c < s x}) =
      q * (μ[|R]).real {x | c ≤ s x} + (1 - q) * (μ[|R]).real {x | c < s x} := by
  have := cond_isProbabilityMeasure hR0
  have := cond_isProbabilityMeasure hRc
  have hcompl : (R ×ˢ (univ : Set ℝ))ᶜ = Rᶜ ×ˢ univ := by ext; simp
  have hf : ∀ r ∈ Icc (-1 : ℝ) 1, fpr (μ.prod noise) (R ×ˢ univ) (smooth s ε) (c + ε / 2 * r) =
      (1 - r) / 2 * (μ[|Rᶜ]).real {x | c ≤ s x} +
        (1 - (1 - r) / 2) * (μ[|Rᶜ]).real {x | c < s x} := fun r hr => by
    rw [fpr, hcompl, cond_prod_noise, accept_smooth _ hs hε hlo hhi hr]
  have ht : ∀ r ∈ Icc (-1 : ℝ) 1, tpr (μ.prod noise) (R ×ˢ univ) (smooth s ε) (c + ε / 2 * r) =
      (1 - r) / 2 * (μ[|R]).real {x | c ≤ s x} +
        (1 - (1 - r) / 2) * (μ[|R]).real {x | c < s x} := fun r hr => by
    rw [tpr, cond_prod_noise, accept_smooth _ hs hε hlo hhi hr]
  have hr : 1 - 2 * q ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hf0 := hf _ hr
  have ht0 := ht _ hr
  have e : (1 - (1 - 2 * q)) / 2 = q := by ring
  rw [e] at hf0 ht0
  rw [← hf0, ← ht0]
  refine le_antisymm (Real.sSup_le ?_ ?_) (tpr_le_roc le_rfl)
  · rintro _ ⟨τ, hτ, rfl⟩
    have hτ' : fpr (μ.prod noise) (R ×ˢ univ) (smooth s ε) τ ≤ _ := hτ
    rcases le_or_gt (c + ε / 2 * (1 - 2 * q)) τ with h | h
    · rw [tpr, tpr, cond_prod_noise]
      exact accept_antitone _ _ h
    · exfalso
      -- a lower threshold inside the noise lets more wrong answers through
      have h1 : c + ε / 2 * (-1) < c + ε / 2 * (1 - 2 * q) := by nlinarith [hq.2]
      obtain ⟨r', hr', hr1, hr2⟩ : ∃ r', r' ∈ Icc (-1 : ℝ) 1 ∧ r' < 1 - 2 * q ∧
          τ ≤ c + ε / 2 * r' := by
        rcases le_or_gt τ (c + ε / 2 * (-1)) with h2 | h2
        · exact ⟨-1, ⟨le_rfl, by norm_num⟩, by linarith [hq.2], h2⟩
        · have h3 : ε / 2 * ((τ - c) / (ε / 2)) = τ - c := by field_simp
          refine ⟨(τ - c) / (ε / 2), ⟨?_, ?_⟩, ?_, by linarith⟩
          · rw [le_div_iff₀ (by linarith)]; linarith
          · rw [div_le_one₀ (by linarith)]; nlinarith [hq.1]
          · rw [div_lt_iff₀ (by linarith)]; linarith
      have h4 : fpr (μ.prod noise) (R ×ˢ univ) (smooth s ε) (c + ε / 2 * r') ≤
          fpr (μ.prod noise) (R ×ˢ univ) (smooth s ε) τ := by
        rw [fpr, fpr, hcompl, cond_prod_noise]
        exact accept_antitone _ _ hr2
      have h5 := h4.trans hτ'
      rw [hf0, hf r' hr'] at h5
      nlinarith
  · rw [tpr, cond_prod_noise]; exact accept_nonneg _ _ _

/-! ### Why the smoothed curve is needed -/

/-- **With ties, the curve of Definition 1 in the ICLR text gives the wrong accuracy.** Under
a score that never varies, that curve is a step and equation (10) gives `π ^ 2` for two
draws. Keeping the first draw, which is a best one, is right with probability `π`, and so is
keeping one at random (`bonShare_const_two`). -/
public theorem constant_score_roc (μ : Measure α) [IsProbabilityMeasure μ] {R : Set α}
    (hR : MeasurableSet R) (hR0 : μ R ≠ 0) (hRc : μ Rᶜ ≠ 0) (c : ℝ) :
    bonAcc (μ.real R) (roc μ R fun _ => c) 2 = μ.real R ^ 2 ∧
      KeepsBest (fun _ : α => c) (fun _ : Fin 2 → α => 0) ∧
      (draws μ 2).real {v | v ((fun _ => 0) v) ∈ R} = μ.real R := by
  have := cond_isProbabilityMeasure hR0
  have := cond_isProbabilityMeasure hRc
  have hroc : ∀ F ∈ Ioo (0 : ℝ) 1, roc μ R (fun _ => c) F = 0 := fun F hF => by
    refine le_antisymm (Real.sSup_le ?_ le_rfl) (roc_nonneg F)
    rintro _ ⟨τ, hτ, rfl⟩
    by_cases h : τ ≤ c
    · have : fpr μ R (fun _ => c) τ = 1 := by simp [fpr, accept, h]
      rw [mem_ofPred_eq, this] at hτ
      exact absurd hτ hF.2.not_ge
    · simp [tpr, accept, h]
  refine ⟨?_, fun v i => le_rfl, ?_⟩
  · have h : ∫ F in (0 : ℝ)..1, roc μ R (fun _ => c) F = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo hroc]
      simp
    have h2 := bonAcc_two_sub (π := μ.real R) (isRocCurve_roc (measurable_const (a := c)) hR0 hRc)
    rw [bonAcc_one, h] at h2
    linarith
  · exact (measurePreserving_eval (fun _ : Fin 2 => μ) 0).measureReal_preimage hR.nullMeasurableSet

end AISafetyAtlas.Goodhart.TestTimeScaling

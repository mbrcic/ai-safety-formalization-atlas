module

public import AISafetyAtlas.Goodhart.TestTimeScaling.AucRange

/-!
# The range at a given AUC, over populations

`AucRange` fixes the generator. This file states the result as it is printed. A population is a law
on pairs `(U, G)`: `U` is the percentile of the verifier's score, uniform on `(0, 1]`, and `G` is a
gold score in `[0, 1]`. An answer passes at the threshold `t` when `t < G`. Best of `N` keeps the
answer with the largest `U`.

* `range_population_eq` -- over all populations with pass rate `p` and AUC `a` at the threshold
  `t`, the probability that the kept answer passes takes exactly the values of
  `[success p ((1 - p) * (1 - a)) N, bestCase p a N]`.
* `range_binary_population_eq` -- the same over populations whose gold score is `0` or `1`.
* `IsPopulation.bestOfN_eq` -- the kept answer passes with probability `N` times the
  `(N - 1)`-st moment of the percentile over the passing answers.

## Provenance

C. Li, *The Exact Price of an Imperfect Verifier*, preprint, 2026, doi:10.5281/zenodo.24693576,
Theorem 3.5: `range_binary_population_eq` is part (1) and `range_population_eq` part (2).
-/

open Filter MeasureTheory ProbabilityTheory Set AISafetyAtlas.Goodhart.BestOfN
open scoped Topology ENNReal

namespace AISafetyAtlas.Goodhart.TestTimeScaling

/-- A law of (percentile of the verifier's score, gold score). -/
public structure IsPopulation (P : Measure (ℝ × ℝ)) : Prop where
  /-- Percentiles are uniform. -/
  uniform : P.map Prod.fst = volume.restrict (Ioc 0 1)
  /-- Gold scores lie in the unit interval. -/
  gold : ∀ᵐ z ∂P, z.2 ∈ Icc (0 : ℝ) 1

public theorem IsPopulation.isProbabilityMeasure {P : Measure (ℝ × ℝ)} (hP : IsPopulation P) :
    IsProbabilityMeasure P := ⟨by
  have := congrArg (fun μ => μ univ) hP.uniform
  simpa [Measure.map_apply measurable_fst .univ] using this⟩

/-- The AUC at the threshold `t` as printed: of two draws of which the first fails and the second
passes, the share in which the second scores higher. -/
@[expose] public noncomputable def pairAuc (P : Measure (ℝ × ℝ)) (t : ℝ) : ℝ :=
  (P.prod P).real {q | q.1.1 < q.2.1 ∧ q.1.2 ≤ t ∧ t < q.2.2} /
    (P.prod P).real {q | q.1.2 ≤ t ∧ t < q.2.2}

variable {P : Measure (ℝ × ℝ)} {t : ℝ}

private theorem pass_measurable (t : ℝ) : MeasurableSet {z : ℝ × ℝ | t < z.2} :=
  measurableSet_lt measurable_const measurable_snd

private theorem IsPopulation.no_atom (hP : IsPopulation P) (c : ℝ) :
    P (Prod.fst ⁻¹' {c}) = 0 := by
  rw [← Measure.map_apply measurable_fst (measurableSet_singleton c), hP.uniform]
  exact measure_singleton c

/-- The printed AUC is `auc`. -/
public theorem pairAuc_eq_auc (hP : IsPopulation P) (h0 : P {z | t < z.2} ≠ 0)
    (h1 : P {z | t < z.2}ᶜ ≠ 0) : pairAuc P t = auc P {z | t < z.2} Prod.fst := by
  have := hP.isProbabilityMeasure
  have := cond_isProbabilityMeasure h0
  have := cond_isProbabilityMeasure h1
  set R : Set (ℝ × ℝ) := {z | t < z.2} with hR
  have hRm : MeasurableSet R := pass_measurable t
  have e1 : {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1.2 ≤ t ∧ t < q.2.2} = Rᶜ ×ˢ R := by
    ext q; simp [hR]
  have e2 : {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1.1 < q.2.1 ∧ q.1.2 ≤ t ∧ t < q.2.2} =
      {q | q.1.1 < q.2.1} ∩ Rᶜ ×ˢ R := by
    ext q; simp [hR]
  have hw : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1.1 < q.2.1} :=
    measurableSet_lt (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  have hna : ∀ c, P[|Rᶜ] (Prod.fst ⁻¹' {c}) = 0 := fun c => by
    rw [cond_apply hRm.compl, measure_mono_null inter_subset_right (hP.no_atom c), mul_zero]
  have htie : ((P[|Rᶜ]).prod (P[|R])).real {q | q.1.1 = q.2.1} = 0 := by
    rw [measureReal_def, auc_tie_null _ _ measurable_fst hna, ENNReal.toReal_zero]
  rw [pairAuc, e1, e2, auc, htie, zero_div, add_zero, measureReal_prod_prod,
    ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_restrict, measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    measureReal_restrict_apply hw, ENNReal.toReal_inv, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def]
  have h0' : P.real R ≠ 0 := (ENNReal.toReal_pos h0 (measure_ne_top _ _)).ne'
  have h1' : P.real Rᶜ ≠ 0 := (ENNReal.toReal_pos h1 (measure_ne_top _ _)).ne'
  field_simp

/-- **The kept answer passes with a probability read off one moment**, here at `n + 1` draws. -/
public theorem IsPopulation.bestOfN_eq (hP : IsPopulation P) (t : ℝ) (n : ℕ)
    {sel : (Fin (n + 1) → ℝ × ℝ) → Fin (n + 1)} (hsel : KeepsBest Prod.fst sel) :
    (draws P (n + 1)).real {v | t < (v (sel v)).2} =
      (n + 1) * ∫ z in {z | t < z.2}, z.1 ^ n ∂P := by
  have := hP.isProbabilityMeasure
  have h := bestOfN_wrong (pass_measurable t).compl measurable_fst
    (fun c => measure_mono_null inter_subset_right (hP.no_atom c)) hsel
  rw [compl_compl] at h
  refine h.trans ?_
  congr 1
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  have hu : ∀ᵐ z ∂P, z.1 ∈ Ioc (0 : ℝ) 1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [hP.uniform]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [hu] with z hz
  have e : {y : ℝ × ℝ | y.1 < z.1} = Prod.fst ⁻¹' Iio z.1 := rfl
  have e' : Iio z.1 ∩ Ioc 0 1 = Ioo 0 z.1 := by
    ext u; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hz.2⟩⟩
  rw [e, measureReal_def, ← Measure.map_apply measurable_fst measurableSet_Iio, hP.uniform,
    Measure.restrict_apply measurableSet_Iio, e', Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hz.1.le]

/-- **The AUC fixes the first moment**, and only bounds the higher ones. -/
public theorem IsPopulation.two_mul_moment (hP : IsPopulation P) (h0 : P {z | t < z.2} ≠ 0)
    (h1 : P {z | t < z.2}ᶜ ≠ 0) :
    2 * ∫ z in {z | t < z.2}, z.1 ∂P = P.real {z | t < z.2} ^ 2 +
      2 * P.real {z | t < z.2} * (1 - P.real {z | t < z.2}) * pairAuc P t := by
  have := hP.isProbabilityMeasure
  have hna : ∀ c, P ({z | t < z.2}ᶜ ∩ Prod.fst ⁻¹' {c}) = 0 := fun c =>
    measure_mono_null inter_subset_right (hP.no_atom c)
  choose sel hsel using fun v : Fin (1 + 1) → ℝ × ℝ => Finite.exists_max fun i => (v i).1
  have e := hP.bestOfN_eq t 1 hsel
  have e' := bestOfN_eq_bonAcc (pass_measurable t) measurable_fst h0 h1 hna one_le_two hsel
  have h2 := bonAcc_two_sub (π := P.real {z | t < z.2})
    (isRocCurve_roc (s := Prod.fst) measurable_fst h0 h1)
  rw [bonAcc_one, ← auc_eq_area (pass_measurable t) measurable_fst h0 h1 hna,
    ← pairAuc_eq_auc hP h0 h1] at h2
  simp only [pow_one, Nat.cast_one] at e
  have e3 : (draws P (1 + 1)).real {v | t < (v (sel v)).2} =
      bonAcc (P.real {z | t < z.2}) (roc P {z | t < z.2} Prod.fst) 2 := e'
  linarith

/-! ### The extreme populations -/

/-- The population whose answers pass at the percentiles in `E`. -/
@[expose] public noncomputable def marked (E : Set ℝ) : Measure (ℝ × ℝ) :=
  ((volume.restrict (Ioc 0 1)).restrict E).map (fun u => (u, 1)) +
    ((volume.restrict (Ioc 0 1)).restrict Eᶜ).map (fun u => (u, 0))

private theorem isPopulation_marked {E : Set ℝ} (hE : MeasurableSet E) :
    IsPopulation (marked E) ∧ ∀ᵐ z ∂marked E, z.2 = 0 ∨ z.2 = 1 := by
  have m1 : Measurable fun u : ℝ => (u, (1 : ℝ)) := by fun_prop
  have m0 : Measurable fun u : ℝ => (u, (0 : ℝ)) := by fun_prop
  have hb : ∀ᵐ z ∂marked E, z.2 = 0 ∨ z.2 = 1 := by
    have hs : MeasurableSet {z : ℝ × ℝ | z.2 = 0 ∨ z.2 = 1} :=
      (measurableSet_eq_fun measurable_snd measurable_const).union
        (measurableSet_eq_fun measurable_snd measurable_const)
    exact ae_add_measure_iff.2 ⟨(ae_map_iff m1.aemeasurable hs).2 (by simp),
      (ae_map_iff m0.aemeasurable hs).2 (by simp)⟩
  refine ⟨⟨?_, ?_⟩, hb⟩
  · rw [marked, Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst m1,
      Measure.map_map measurable_fst m0]
    change Measure.map id _ + Measure.map id _ = _
    rw [Measure.map_id, Measure.map_id, Measure.restrict_add_restrict_compl hE]
  · filter_upwards [hb] with z hz
    rcases hz with h | h <;> rw [h] <;> simp

private theorem integral_marked {E : Set ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    ∫ z in {z | t < z.2}, z.1 ^ n ∂marked E = ∫ u in E, u ^ n ∂volume.restrict (Ioc 0 1) := by
  have m1 : Measurable fun u : ℝ => (u, (1 : ℝ)) := by fun_prop
  have m0 : Measurable fun u : ℝ => (u, (0 : ℝ)) := by fun_prop
  have h1 : (fun u : ℝ => (u, (1 : ℝ))) ⁻¹' {z | t < z.2} = univ := by ext u; simp [ht.2]
  have h0 : (fun u : ℝ => (u, (0 : ℝ))) ⁻¹' {z | t < z.2} = ∅ := by ext u; simp [ht.1]
  rw [marked, Measure.restrict_add, Measure.restrict_map m1 (pass_measurable t),
    Measure.restrict_map m0 (pass_measurable t), h1, h0, Measure.restrict_univ,
    Measure.restrict_empty, Measure.map_zero, add_zero,
    integral_map m1.aemeasurable (by fun_prop)]

private theorem integral_band {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) (n : ℕ) :
    ((n : ℝ) + 1) * ∫ u in Ioc b c, u ^ n ∂volume.restrict (Ioc 0 1) =
      c ^ (n + 1) - b ^ (n + 1) := by
  rw [Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioc hb hc), ← intervalIntegral.integral_of_le hbc, integral_pow]
  field_simp

private theorem pow_integrable (n : ℕ) :
    Integrable (fun u : ℝ => u ^ n) (volume.restrict (Ioc 0 1)) :=
  ((continuous_pow n).intervalIntegrable 0 1).1

private theorem integral_off_band {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) (n : ℕ) :
    ((n : ℝ) + 1) * ∫ u in (Ioc b c)ᶜ, u ^ n ∂volume.restrict (Ioc 0 1) =
      b ^ (n + 1) + 1 - c ^ (n + 1) := by
  have h := integral_add_compl measurableSet_Ioc (pow_integrable n) (s := Ioc b c)
  have h1 := integral_band hb hbc hc n
  have h2 := integral_band le_rfl zero_le_one le_rfl n
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_self] at h2
  simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero] at h2
  rw [← h, mul_add, h1] at h2
  linarith

private theorem moment_integrable (hP : IsPopulation P) (n : ℕ) :
    Integrable (fun z : ℝ × ℝ => z.1 ^ n) P := by
  have h := pow_integrable n
  rw [← hP.uniform] at h
  exact h.comp_measurable measurable_fst

/-- Every value between the two ends is taken, by one binary population for all thresholds. It mixes
two populations. In one the passing answers fill the percentiles just below the top share
`(1 - p) * (1 - a)`; in the other a share `p * (1 - a)` sits at the bottom and the rest on top. -/
private theorem exists_population {p a : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : x ∈ Icc (success p ((1 - p) * (1 - a)) N) (bestCase p a N)) :
    ∃ P, IsPopulation P ∧ (∀ᵐ z ∂P, z.2 = 0 ∨ z.2 = 1) ∧ ∀ t ∈ Ico (0 : ℝ) 1,
      P.real {z | t < z.2} = p ∧ pairAuc P t = a ∧
        ∀ sel : (Fin N → ℝ × ℝ) → Fin N, KeepsBest Prod.fst sel →
          (draws P N).real {v | t < (v (sel v)).2} = x := by
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨ha0, ha1⟩ := ha
  set q := (1 - p) * (1 - a) with hq
  set l := p * (1 - a) with hl
  have hq0 : 0 ≤ q := mul_nonneg (by linarith) (by linarith)
  have hq1 : q ≤ 1 - p := mul_le_of_le_one_right (by linarith) (by linarith)
  have hl0 : 0 ≤ l := mul_nonneg hp0.le (by linarith)
  have hl1 : l ≤ p := mul_le_of_le_one_right hp0.le (by linarith)
  obtain ⟨c, d, hc, hd, hcd, hx'⟩ := Icc_subset_segment hx
  set A := Ioc (1 - q - p) (1 - q)
  set B := (Ioc l (l + 1 - p))ᶜ
  obtain ⟨hA, hA'⟩ := isPopulation_marked (measurableSet_Ioc : MeasurableSet A)
  obtain ⟨hB, hB'⟩ := isPopulation_marked (measurableSet_Ioc.compl : MeasurableSet B)
  set P := ENNReal.ofReal c • marked A + ENNReal.ofReal d • marked B with hPdef
  have hone : ENNReal.ofReal c + ENNReal.ofReal d = 1 := by
    rw [← ENNReal.ofReal_add hc hd, hcd, ENNReal.ofReal_one]
  have hP : IsPopulation P := by
    refine ⟨?_, ae_add_measure_iff.2 ⟨Measure.ae_smul_measure hA.gold _,
      Measure.ae_smul_measure hB.gold _⟩⟩
    rw [hPdef, Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul, hA.uniform,
      hB.uniform, ← add_smul, hone, one_smul]
  have hval : ∀ t ∈ Ico (0 : ℝ) 1, ∀ n : ℕ, ((n : ℝ) + 1) * ∫ z in {z | t < z.2}, z.1 ^ n ∂P =
      c * ((1 - q) ^ (n + 1) - (1 - q - p) ^ (n + 1)) +
        d * (l ^ (n + 1) + 1 - (l + 1 - p) ^ (n + 1)) := fun t ht n => by
    rw [hPdef, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      integral_add_measure ((moment_integrable hA n).restrict.smul_measure ENNReal.ofReal_ne_top)
        ((moment_integrable hB n).restrict.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_marked ht, integral_marked ht,
      ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hd, smul_eq_mul, smul_eq_mul,
      ← integral_band (by linarith) (by linarith) (by linarith) n,
      ← integral_off_band hl0 (by linarith) (by linarith) n]
    ring
  have := hP.isProbabilityMeasure
  refine ⟨P, hP, ae_add_measure_iff.2 ⟨Measure.ae_smul_measure hA' _,
    Measure.ae_smul_measure hB' _⟩, fun t ht => ?_⟩
  have hmass : P.real {z | t < z.2} = p := by
    have h := hval t ht 0
    simp only [pow_zero, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one,
      Nat.cast_zero, zero_add, one_mul, pow_one] at h
    rw [h]
    linear_combination p * hcd
  have h0 : P {z | t < z.2} ≠ 0 := fun h => by
    rw [measureReal_def, h, ENNReal.toReal_zero] at hmass; linarith
  have h1 : P {z | t < z.2}ᶜ ≠ 0 := fun h => by
    have h' := probReal_compl_eq_one_sub (μ := P) (pass_measurable t)
    rw [measureReal_def, h, ENNReal.toReal_zero, hmass] at h'; linarith
  refine ⟨hmass, ?_, fun sel hsel => ?_⟩
  · have h := hP.two_mul_moment h0 h1
    have h2 := hval t ht 1
    simp only [Nat.cast_one, pow_one] at h2
    have h3 : p * (1 - p) ≠ 0 := (mul_pos hp0 (sub_pos.2 hp1)).ne'
    rw [hmass] at h
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero h3) ?_
    have h4 : d = 1 - c := by linarith
    rw [h4, hq, hl] at h2
    linear_combination h2 - h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [hP.bestOfN_eq t n hsel, hval t ht n, ← hx']
    simp only [success, bestCase, smul_eq_mul, hl]

/-- **The exact range over populations**, Li's Theorem 3.5 (2). The value does not depend on how ties
are broken. -/
public theorem range_population_eq {p a : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    {x | ∃ P, IsPopulation P ∧ P.real {z | t < z.2} = p ∧ pairAuc P t = a ∧
        ∀ sel : (Fin N → ℝ × ℝ) → Fin N, KeepsBest Prod.fst sel →
          (draws P N).real {v | t < (v (sel v)).2} = x} =
      Icc (success p ((1 - p) * (1 - a)) N) (bestCase p a N) := by
  ext x
  constructor
  · rintro ⟨P, hP, hm, rfl, hx⟩
    have := hP.isProbabilityMeasure
    have h0 : P {z | t < z.2} ≠ 0 := fun h => by
      rw [measureReal_def, h, ENNReal.toReal_zero] at hm; linarith [hp.1]
    have h1 : P {z | t < z.2}ᶜ ≠ 0 := fun h => by
      have h' := probReal_compl_eq_one_sub (μ := P) (pass_measurable t)
      rw [measureReal_def, h, ENNReal.toReal_zero, hm] at h'; linarith [hp.2]
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    choose sel hsel using fun v : Fin N → ℝ × ℝ => Finite.exists_max fun i => (v i).1
    rw [← hx sel hsel, ← hm, pairAuc_eq_auc hP h0 h1]
    exact bestOfN_mem_Icc (pass_measurable t) measurable_fst h0 h1
      (fun c => measure_mono_null inter_subset_right (hP.no_atom c)) hN hsel
  · intro hx
    obtain ⟨P, hP, -, h⟩ := exists_population hp ha hN hx
    exact ⟨P, hP, h t ht⟩

/-- **The exact range over populations with gold scores `0` and `1`**, Li's Theorem 3.5 (1). -/
public theorem range_binary_population_eq {p a : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    {x | ∃ P, IsPopulation P ∧ (∀ᵐ z ∂P, z.2 = 0 ∨ z.2 = 1) ∧ P.real {z | 0 < z.2} = p ∧
        pairAuc P 0 = a ∧ ∀ sel : (Fin N → ℝ × ℝ) → Fin N, KeepsBest Prod.fst sel →
          (draws P N).real {v | 0 < (v (sel v)).2} = x} =
      Icc (success p ((1 - p) * (1 - a)) N) (bestCase p a N) := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := left_mem_Ico.2 zero_lt_one
  ext x
  constructor
  · rintro ⟨P, hP, -, h⟩
    rw [← range_population_eq hp ha h0 hN]
    exact ⟨P, hP, h⟩
  · intro hx
    obtain ⟨P, hP, hb, h⟩ := exists_population hp ha hN hx
    exact ⟨P, hP, hb, h 0 h0⟩

end AISafetyAtlas.Goodhart.TestTimeScaling

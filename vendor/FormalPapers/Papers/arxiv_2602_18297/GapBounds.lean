module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Usman Anwar, Tim Bakker, Dana Kianfar,
   Cristina Pinneri, Christos Louizos, "Analyzing and Improving Chain-of-Thought Monitorability
   Through Information Theory", arXiv:2602.18297 (v2), https://arxiv.org/abs/2602.18297v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2602_18297.Defs
public import PaperLib.Compat.TotalVariation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.Compat.KullbackLeibler
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Total Variation, Discrete KL, and Three-Variable Bayesian Accuracy Gap

Establishes the discrete $\ell^1$ characterization of `MeasureTheory.tvDist` on finite
probability mass functions, the finite-space discrete Pinsker inequality, absolute continuity
finiteness for mixture dominating measures, the three-variable conditional mutual information
formula on `tripleJointPMF`, and the general Bayesian accuracy-gap bound via Pinsker and
Cauchy–Schwarz.

## Main declarations
- `tvDist_pmf_eq_sum_abs`, `sum_abs_sub_le_sqrt_two_klDiv`.
- `klDiv_le_bind_ne_top`, `toReal_klDiv_pmf_eq_sum`.
- `tripleJointPMF`, `tripleJointPMF_apply`, `condMutualInfoRVReal_triple_eq_sum_klDiv`.
- `bayesAccuracyGap_nonneg`, `bayesAccuracyGap_le_sqrt_two_cmi`.

## Source correspondence
Supporting discrete total-variation, Pinsker, and three-variable CMI infrastructure for proofs in
`content/appendix.tex` (`arXiv:2602.18297v2`, Appendix H and
Appendix I):
- Used by Proposition 2.7, Proposition I.4, and Proposition I.6.

## Formalization notes
None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2602_18297

section TotalVariationAndBayesianGap

private lemma toReal_measureReal_pmf_apply {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (p : PMF 𝒴) (s : Set 𝒴) :
    p.toMeasure.real s = ∑ y : 𝒴, s.indicator (fun y ↦ (p y).toReal) y := by
  rw [Measure.real_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun y _ ↦ ne_top_of_le_ne_top (PMF.apply_ne_top _ _)
      (Set.indicator_le_self _ _ _))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ s <;> simp [hy]

/-- On a finite space, `MeasureTheory.tvDist p.toMeasure q.toMeasure` equals the $\ell^1$
distance $\sum_y |p(y) - q(y)|$. -/
theorem tvDist_pmf_eq_sum_abs {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (p q : PMF 𝒴) :
    tvDist p.toMeasure q.toMeasure = ∑ y : 𝒴, |(p y).toReal - (q y).toReal| := by
  classical
  let s : Set 𝒴 := {y | (q y).toReal ≤ (p y).toReal}
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  have hsum_eq : ∑ y : 𝒴, ((p y).toReal - (q y).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_toReal_eq_one, q.sum_toReal_eq_one, sub_self]
  have hpos_neg :
      (∑ y ∈ Finset.univ.filter (fun y ↦ (q y).toReal ≤ (p y).toReal),
          ((p y).toReal - (q y).toReal)) =
        ∑ y ∈ Finset.univ.filter (fun y ↦ (p y).toReal < (q y).toReal),
          ((q y).toReal - (p y).toReal) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y ↦ (q y).toReal ≤ (p y).toReal) (fun y ↦ (p y).toReal - (q y).toReal)
    rw [hsum_eq] at hsplit
    have hneg : ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ (q y).toReal ≤ (p y).toReal),
        ((p y).toReal - (q y).toReal) =
        - ∑ y ∈ Finset.univ.filter (fun y ↦ (p y).toReal < (q y).toReal),
          ((q y).toReal - (p y).toReal) := by
      simp_rw [not_le, ← neg_sub (q _).toReal (p _).toReal, Finset.sum_neg_distrib]
    linarith
  have hsum_abs : ∑ y : 𝒴, |(p y).toReal - (q y).toReal| =
      2 * ∑ y ∈ Finset.univ.filter (fun y ↦ (q y).toReal ≤ (p y).toReal),
        ((p y).toReal - (q y).toReal) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y ↦ (q y).toReal ≤ (p y).toReal) (fun y ↦ |(p y).toReal - (q y).toReal|)]
    have h1 : ∑ y ∈ Finset.univ.filter (fun y ↦ (q y).toReal ≤ (p y).toReal),
        |(p y).toReal - (q y).toReal| =
        ∑ y ∈ Finset.univ.filter (fun y ↦ (q y).toReal ≤ (p y).toReal),
          ((p y).toReal - (q y).toReal) :=
      Finset.sum_congr rfl fun y hy ↦ abs_of_nonneg (sub_nonneg.2 (Finset.mem_filter.1 hy).2)
    have h2 : ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ (q y).toReal ≤ (p y).toReal),
        |(p y).toReal - (q y).toReal| =
        ∑ y ∈ Finset.univ.filter (fun y ↦ (p y).toReal < (q y).toReal),
          ((q y).toReal - (p y).toReal) := by
      simp_rw [not_le]
      exact Finset.sum_congr rfl fun y hy ↦ by
        rw [abs_sub_comm]
        exact abs_of_pos (sub_pos.2 (Finset.mem_filter.1 hy).2)
    rw [h1, h2, ← hpos_neg, two_mul]
  have hprob_sub_le_one : ∀ (μ ν : Measure 𝒴) [IsProbabilityMeasure μ] (A : Set 𝒴),
      μ A - ν A ≤ 1 := fun μ ν _ A ↦
    tsub_le_self.trans ((measure_mono (Set.subset_univ A)).trans_eq measure_univ)
  have hle_tv : ∑ y : 𝒴, |(p y).toReal - (q y).toReal| ≤ tvDist p.toMeasure q.toMeasure := by
    have hev : (p.toMeasure.real s - q.toMeasure.real s) =
        ∑ y ∈ Finset.univ.filter (fun y ↦ (q y).toReal ≤ (p y).toReal),
          ((p y).toReal - (q y).toReal) := by
      rw [toReal_measureReal_pmf_apply, toReal_measureReal_pmf_apply, ← Finset.sum_sub_distrib,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : (q y).toReal ≤ (p y).toReal <;> simp [s, hy]
    have hsc : (q.toMeasure.real sᶜ - p.toMeasure.real sᶜ) =
        ∑ y ∈ Finset.univ.filter (fun y ↦ (p y).toReal < (q y).toReal),
          ((q y).toReal - (p y).toReal) := by
      rw [toReal_measureReal_pmf_apply, toReal_measureReal_pmf_apply, ← Finset.sum_sub_distrib,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : (p y).toReal < (q y).toReal
      · have hys : y ∈ sᶜ := by simpa [s] using hy
        simp [hys, hy]
      · have hys : y ∉ sᶜ := by simpa [s] using hy
        simp [hys, hy]
    have hsup1_ne : (⨆ (A : Set 𝒴) (_ : MeasurableSet A), p.toMeasure A - q.toMeasure A) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (iSup₂_le fun A _ ↦ hprob_sub_le_one _ _ A)
    have hsup2_ne : (⨆ (A : Set 𝒴) (_ : MeasurableSet A), q.toMeasure A - p.toMeasure A) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (iSup₂_le fun A _ ↦ hprob_sub_le_one _ _ A)
    have htv_eq : tvDist p.toMeasure q.toMeasure =
        (⨆ (A : Set 𝒴) (_ : MeasurableSet A), p.toMeasure A - q.toMeasure A).toReal +
        (⨆ (A : Set 𝒴) (_ : MeasurableSet A), q.toMeasure A - p.toMeasure A).toReal := by
      rw [tvDist, etvDist_eq_iSup_sub_add_iSup_sub, ENNReal.toReal_add hsup1_ne hsup2_ne]
    have hA : (p.toMeasure.real s - q.toMeasure.real s) ≤
        (⨆ (A : Set 𝒴) (_ : MeasurableSet A), p.toMeasure A - q.toMeasure A).toReal := by
      have hsub : ENNReal.ofReal (p.toMeasure.real s - q.toMeasure.real s) ≤
          ⨆ (A : Set 𝒴) (_ : MeasurableSet A), p.toMeasure A - q.toMeasure A := by
        refine le_iSup₂_of_le s hs ?_
        by_cases hle' : q.toMeasure s ≤ p.toMeasure s
        · rw [Measure.real_def, Measure.real_def,
            ← ENNReal.toReal_sub_of_le hle' (measure_ne_top _ _),
            ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top _ _))]
        · have hlt : p.toMeasure.real s - q.toMeasure.real s ≤ 0 :=
            sub_nonpos.2 (ENNReal.toReal_mono (measure_ne_top _ _) (le_of_not_ge hle'))
          simp [ENNReal.ofReal_of_nonpos hlt]
      exact (ENNReal.ofReal_le_iff_le_toReal hsup1_ne).1 hsub
    have hB : (q.toMeasure.real sᶜ - p.toMeasure.real sᶜ) ≤
        (⨆ (A : Set 𝒴) (_ : MeasurableSet A), q.toMeasure A - p.toMeasure A).toReal := by
      have hsub : ENNReal.ofReal (q.toMeasure.real sᶜ - p.toMeasure.real sᶜ) ≤
          ⨆ (A : Set 𝒴) (_ : MeasurableSet A), q.toMeasure A - p.toMeasure A := by
        refine le_iSup₂_of_le sᶜ hs.compl ?_
        by_cases hle' : p.toMeasure sᶜ ≤ q.toMeasure sᶜ
        · rw [Measure.real_def, Measure.real_def,
            ← ENNReal.toReal_sub_of_le hle' (measure_ne_top _ _),
            ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top _ _))]
        · have hlt : q.toMeasure.real sᶜ - p.toMeasure.real sᶜ ≤ 0 :=
            sub_nonpos.2 (ENNReal.toReal_mono (measure_ne_top _ _) (le_of_not_ge hle'))
          simp [ENNReal.ofReal_of_nonpos hlt]
      exact (ENNReal.ofReal_le_iff_le_toReal hsup2_ne).1 hsub
    rw [hsum_abs, two_mul]
    calc ∑ y ∈ Finset.univ.filter (fun y ↦ (q y).toReal ≤ (p y).toReal),
            ((p y).toReal - (q y).toReal) +
          ∑ y ∈ Finset.univ.filter (fun y ↦ (q y).toReal ≤ (p y).toReal),
            ((p y).toReal - (q y).toReal)
        = (p.toMeasure.real s - q.toMeasure.real s) +
            (q.toMeasure.real sᶜ - p.toMeasure.real sᶜ) := by rw [hev, hpos_neg, hsc]
      _ ≤ tvDist p.toMeasure q.toMeasure := by rw [htv_eq]; exact add_le_add hA hB
  have htv_le : tvDist p.toMeasure q.toMeasure ≤ ∑ y : 𝒴, |(p y).toReal - (q y).toReal| := by
    have hsup1 : ⨆ (A : Set 𝒴) (_ : MeasurableSet A), p.toMeasure A - q.toMeasure A ≤
        ENNReal.ofReal (∑ y ∈ Finset.univ.filter (fun y ↦ (q y).toReal ≤ (p y).toReal),
          ((p y).toReal - (q y).toReal)) := by
      refine iSup₂_le fun A _ ↦ ?_
      by_cases hle' : q.toMeasure A ≤ p.toMeasure A
      · rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top _ _)),
          ENNReal.toReal_sub_of_le hle' (measure_ne_top _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Measure.real_def, ← Measure.real_def, toReal_measureReal_pmf_apply,
          toReal_measureReal_pmf_apply, ← Finset.sum_sub_distrib]
        calc ∑ y : 𝒴, (A.indicator (fun y ↦ (p y).toReal) y -
                A.indicator (fun y ↦ (q y).toReal) y)
            ≤ ∑ y : 𝒴, max (A.indicator (fun y ↦ (p y).toReal) y -
                A.indicator (fun y ↦ (q y).toReal) y) 0 :=
              Finset.sum_le_sum fun y _ ↦ le_max_left _ _
          _ ≤ ∑ y : 𝒴,
                if (q y).toReal ≤ (p y).toReal then ((p y).toReal - (q y).toReal) else 0 := by
              refine Finset.sum_le_sum fun y _ ↦ ?_
              by_cases hyA : y ∈ A <;> by_cases hy : (q y).toReal ≤ (p y).toReal <;>
                simp [hyA, hy, le_of_not_ge]
          _ = ∑ y ∈ Finset.univ.filter (fun y ↦ (q y).toReal ≤ (p y).toReal),
                ((p y).toReal - (q y).toReal) := by rw [← Finset.sum_filter]
      · rw [tsub_eq_zero_of_le (le_of_not_ge hle')]
        exact bot_le
    have hsup2 : ⨆ (A : Set 𝒴) (_ : MeasurableSet A), q.toMeasure A - p.toMeasure A ≤
        ENNReal.ofReal (∑ y ∈ Finset.univ.filter (fun y ↦ (p y).toReal < (q y).toReal),
          ((q y).toReal - (p y).toReal)) := by
      refine iSup₂_le fun A _ ↦ ?_
      by_cases hle' : p.toMeasure A ≤ q.toMeasure A
      · rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top _ _)),
          ENNReal.toReal_sub_of_le hle' (measure_ne_top _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Measure.real_def, ← Measure.real_def, toReal_measureReal_pmf_apply,
          toReal_measureReal_pmf_apply, ← Finset.sum_sub_distrib]
        calc ∑ y : 𝒴, (A.indicator (fun y ↦ (q y).toReal) y -
                A.indicator (fun y ↦ (p y).toReal) y)
            ≤ ∑ y : 𝒴, max (A.indicator (fun y ↦ (q y).toReal) y -
                A.indicator (fun y ↦ (p y).toReal) y) 0 :=
              Finset.sum_le_sum fun y _ ↦ le_max_left _ _
          _ ≤ ∑ y : 𝒴,
                if (p y).toReal < (q y).toReal then ((q y).toReal - (p y).toReal) else 0 := by
              refine Finset.sum_le_sum fun y _ ↦ ?_
              by_cases hyA : y ∈ A <;> by_cases hy : (p y).toReal < (q y).toReal
              · simp [hyA, hy, le_of_lt hy]
              · simp [hyA, hy, not_lt.1 hy]
              · simp [hyA, hy, le_of_lt hy]
              · simp [hyA, hy]
          _ = ∑ y ∈ Finset.univ.filter (fun y ↦ (p y).toReal < (q y).toReal),
                ((q y).toReal - (p y).toReal) := by rw [← Finset.sum_filter]
      · rw [tsub_eq_zero_of_le (le_of_not_ge hle')]
        exact bot_le
    have h1_nn : 0 ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ (q y).toReal ≤ (p y).toReal),
        ((p y).toReal - (q y).toReal) :=
      Finset.sum_nonneg fun y hy ↦ sub_nonneg.2 (Finset.mem_filter.1 hy).2
    have h2_nn : 0 ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ (p y).toReal < (q y).toReal),
        ((q y).toReal - (p y).toReal) :=
      Finset.sum_nonneg fun y hy ↦ sub_nonneg.2 (le_of_lt (Finset.mem_filter.1 hy).2)
    have hsum_nn : 0 ≤ ∑ y : 𝒴, |(p y).toReal - (q y).toReal| :=
      Finset.sum_nonneg fun y _ ↦ abs_nonneg _
    rw [tvDist]
    refine ENNReal.toReal_le_of_le_ofReal hsum_nn ?_
    rw [etvDist_eq_iSup_sub_add_iSup_sub]
    calc (⨆ (A : Set 𝒴) (_ : MeasurableSet A), p.toMeasure A - q.toMeasure A) +
          ⨆ (A : Set 𝒴) (_ : MeasurableSet A), q.toMeasure A - p.toMeasure A
        ≤ ENNReal.ofReal (∑ y ∈ Finset.univ.filter (fun y ↦ (q y).toReal ≤ (p y).toReal),
              ((p y).toReal - (q y).toReal)) +
          ENNReal.ofReal (∑ y ∈ Finset.univ.filter (fun y ↦ (p y).toReal < (q y).toReal),
              ((q y).toReal - (p y).toReal)) := add_le_add hsup1 hsup2
      _ = ENNReal.ofReal (∑ y : 𝒴, |(p y).toReal - (q y).toReal|) := by
          rw [← ENNReal.ofReal_add h1_nn h2_nn, ← hpos_neg, ← two_mul, ← hsum_abs]
  exact le_antisymm htv_le hle_tv

/-- Pinsker's inequality in $\ell^1$ form for discrete probability mass functions:
$\sum_y |p(y) - q(y)| \le \sqrt{2 \mathrm{KL}(p \Vert q)}$ whenever
`klDiv p.toMeasure q.toMeasure ≠ ∞`. -/
theorem sum_abs_sub_le_sqrt_two_klDiv {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (p q : PMF 𝒴)
    (hfin : klDiv p.toMeasure q.toMeasure ≠ ∞) :
    ∑ y : 𝒴, |(p y).toReal - (q y).toReal| ≤
      Real.sqrt (2 * (klDiv p.toMeasure q.toMeasure).toReal) := by
  rw [← tvDist_pmf_eq_sum_abs]
  have hsq : etvDist p.toMeasure q.toMeasure ^ 2 ≤ 2 * klDiv p.toMeasure q.toMeasure :=
    TauCeti.etvDist_sq_le_two_mul_klDiv
  have htv_sq :
      tvDist p.toMeasure q.toMeasure ^ 2 ≤ 2 * (klDiv p.toMeasure q.toMeasure).toReal := by
    have hnn : 0 ≤ (2 * (klDiv p.toMeasure q.toMeasure).toReal : ℝ) :=
      mul_nonneg zero_le_two ENNReal.toReal_nonneg
    rw [tvDist, ← ENNReal.toReal_pow]
    refine ENNReal.toReal_le_of_le_ofReal hnn ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hfin]
    simpa [ENNReal.ofReal_ofNat] using hsq
  exact Real.le_sqrt_of_sq_le htv_sq

/-- If `b` lies in the support of `p`, then `k b` is dominated by `p.bind k` and their
Kullback–Leibler divergence is finite. -/
theorem klDiv_le_bind_ne_top {β γ : Type*} [Finite γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (p : PMF β) (k : β → PMF γ) {b : β} (hb : p b ≠ 0) :
    klDiv (k b).toMeasure (p.bind k).toMeasure ≠ ∞ := by
  have hac : (k b).toMeasure ≪ (p.bind k).toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [PMF.toMeasure_apply_eq_zero_iff _ hs, Set.disjoint_left] at h0 ⊢
    intro c hc hcs
    apply h0 _ hcs
    rw [PMF.mem_support_iff] at hc ⊢
    intro hbind0
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero] at hbind0
    exact hc ((mul_eq_zero.1 (hbind0 b)).resolve_left hb)
  exact (klDiv_ne_top_iff).2 ⟨hac, Integrable.of_finite⟩

/-- When `klDiv p.toMeasure q.toMeasure ≠ ∞` on a finite space, `klDiv` equals its
discrete natural-log sum. -/
theorem toReal_klDiv_pmf_eq_sum {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (p q : PMF γ) (hfin : klDiv p.toMeasure q.toMeasure ≠ ∞) :
    (klDiv p.toMeasure q.toMeasure).toReal =
      ∑ c : γ, (p c).toReal * Real.log ((p c).toReal / (q c).toReal) := by
  have hac : p.toMeasure ≪ q.toMeasure := (klDiv_ne_top_iff.1 hfin).1
  rw [klDiv_eq_lintegral_klFun_of_ac hac, lintegral_fintype,
    ENNReal.toReal_sum (fun c _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  have hsum_p : ∑ c : γ, (p c).toReal = 1 := p.sum_toReal_eq_one
  have hsum_q : ∑ c : γ, (q c).toReal = 1 := q.sum_toReal_eq_one
  have hterm : ∀ c : γ,
      (ENNReal.ofReal (klFun ((p.toMeasure.rnDeriv q.toMeasure c).toReal)) *
        q.toMeasure {c}).toReal =
      (p c).toReal * Real.log ((p c).toReal / (q c).toReal) - ((p c).toReal - (q c).toReal) := by
    intro c
    by_cases hqc : q c = 0
    · have hq0m : q.toMeasure {c} = 0 := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)]
        exact hqc
      have hp0m : p.toMeasure {c} = 0 := hac hq0m
      have hp0 : p c = 0 := by
        rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)] at hp0m
      rw [hq0m, mul_zero, ENNReal.toReal_zero, hqc, hp0]
      simp
    · have hq0m : q.toMeasure {c} ≠ 0 := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)]
        exact hqc
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (klFun_nonneg ENNReal.toReal_nonneg),
        Measure.rnDeriv_eq_measure_singleton_div hq0m (measure_ne_top _ _), ENNReal.toReal_div,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)]
      have hqpos : 0 < (q c).toReal := ENNReal.toReal_pos hqc (PMF.apply_ne_top _ _)
      by_cases hpc : p c = 0
      · simp [hpc, klFun]
      · have hne : (q c).toReal ≠ 0 := hqpos.ne'
        rw [klFun]
        field_simp
        ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_p, hsum_q, sub_self, sub_zero]

/-- Three-variable conditional PMF joint:
$(A, B, C) \sim a \otimes b(\cdot \mid A) \otimes c(\cdot \mid A, B)$. -/
def tripleJointPMF {α β γ : Type*} (aDist : PMF α) (bKernel : α → PMF β)
    (cKernel : α → β → PMF γ) : PMF (α × β × γ) :=
  aDist.bind fun a ↦ (bKernel a).bind fun b ↦ (cKernel a b).map fun c ↦ (a, b, c)

@[simp]
theorem tripleJointPMF_apply {α β γ : Type*} (aDist : PMF α) (bKernel : α → PMF β)
    (cKernel : α → β → PMF γ) (a : α) (b : β) (c : γ) :
    tripleJointPMF aDist bKernel cKernel (a, b, c) = aDist a * bKernel a b * cKernel a b c := by
  classical
  rw [tripleJointPMF, PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.bind_apply, tsum_eq_single b]
    · simp [PMF.map_apply, mul_assoc]
    · intro b' hb'
      have hmap : ((cKernel a b').map fun c' ↦ (a, b', c')) (a, b, c) = 0 := by
        rw [PMF.map_apply, ENNReal.tsum_eq_zero]
        intro c'
        simp only [ite_eq_right_iff, Prod.mk.injEq, and_imp]
        intro _ hb _
        exact (hb' hb.symm).elim
      simp [hmap]
  · intro a' ha'
    have hbind : ((bKernel a').bind fun b' ↦
        (cKernel a' b').map fun c' ↦ (a', b', c')) (a, b, c) = 0 := by
      rw [PMF.bind_apply, ENNReal.tsum_eq_zero]
      intro b'
      have hmap : ((cKernel a' b').map fun c' ↦ (a', b', c')) (a, b, c) = 0 := by
        rw [PMF.map_apply, ENNReal.tsum_eq_zero]
        intro c'
        simp only [ite_eq_right_iff, Prod.mk.injEq, and_imp]
        intro ha _ _
        exact (ha' ha.symm).elim
      simp [hmap]
    simp [hbind]

private lemma toReal_tripleJoint_sum_ab {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (aDist : PMF α) (bKernel : α → PMF β) (cKernel : α → β → PMF γ) :
    let P := (tripleJointPMF aDist bKernel cKernel).toMeasure
    ∀ (a : α) (c : γ), P.real ((fun ω : α × β × γ ↦ (ω.2.2, ω.1)) ⁻¹' {(c, a)}) =
      (aDist a).toReal * ((bKernel a).bind (cKernel a) c).toReal := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let _ := Fintype.ofFinite γ
  intro P a c
  rw [Measure.real_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun ω _ ↦ ne_top_of_le_ne_top (PMF.apply_ne_top _ _)
      (Set.indicator_le_self _ _ _)),
    Fintype.sum_prod_type]
  have ha : ∀ a' : α, a' ≠ a → ∑ x : β × γ,
      (((fun ω : α × β × γ ↦ (ω.2.2, ω.1)) ⁻¹' {(c, a)}).indicator
        (tripleJointPMF aDist bKernel cKernel) (a', x)).toReal = 0 := by
    intro a' ha'
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hnot : (a', x) ∉ (fun ω : α × β × γ ↦ (ω.2.2, ω.1)) ⁻¹' {(c, a)} := by
      simp [ha']
    simp [Set.indicator_of_notMem hnot]
  rw [Finset.sum_eq_single a (fun a' _ ha' ↦ ha a' ha')
    (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
  rw [Fintype.sum_prod_type]
  have hb : ∀ b : β, ∑ c' : γ,
      (((fun ω : α × β × γ ↦ (ω.2.2, ω.1)) ⁻¹' {(c, a)}).indicator
        (tripleJointPMF aDist bKernel cKernel) (a, b, c')).toReal =
      (aDist a).toReal * (bKernel a b).toReal * (cKernel a b c).toReal := by
    intro b
    rw [Finset.sum_eq_single c]
    · simp [ENNReal.toReal_mul, mul_assoc]
    · intro c' _ hc'
      have hnot : (a, b, c') ∉ (fun ω : α × β × γ ↦ (ω.2.2, ω.1)) ⁻¹' {(c, a)} := by
        simp [hc']
      simp [Set.indicator_of_notMem hnot]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  simp_rw [hb, mul_assoc, ← Finset.mul_sum, PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun b _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _))]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ENNReal.toReal_mul.symm

/-- Conditional mutual information $I(C; B \mid A)$ on `tripleJointPMF` equals the expected
KL divergence $\mathbb{E}_{A, B}[\mathrm{KL}(c(\cdot \mid A, B) \Vert c(\cdot \mid A))]$. -/
theorem condMutualInfoRVReal_triple_eq_sum_klDiv {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (aDist : PMF α) (bKernel : α → PMF β) (cKernel : α → β → PMF γ) :
    let P := (tripleJointPMF aDist bKernel cKernel).toMeasure
    condMutualInfoRVReal (fun ω : α × β × γ ↦ ω.2.2) (fun ω ↦ ω.2.1) (fun ω ↦ ω.1) P =
      ∑ a : α, ∑ b : β, (aDist a).toReal * (bKernel a b).toReal *
        (klDiv (cKernel a b).toMeasure ((bKernel a).bind (cKernel a)).toMeasure).toReal := by
  classical
  intro P
  let C : α × β × γ → γ := fun ω ↦ ω.2.2
  let B : α × β × γ → β := fun ω ↦ ω.2.1
  let A : α × β × γ → α := fun ω ↦ ω.1
  have hC : AEMeasurable C P := measurable_of_countable C |>.aemeasurable
  have hB : AEMeasurable B P := measurable_of_countable B |>.aemeasurable
  have hA : AEMeasurable A P := measurable_of_countable A |>.aemeasurable
  rw [condMutualInfoRVReal_eq_cond_sub hC hB hA]
  have hCA_eq : condEntropyRVReal C A P =
      ∑ a : α, ∑ b : β, ∑ c : γ,
        (aDist a).toReal * (bKernel a b).toReal * (cKernel a b c).toReal *
          Real.log ((aDist a).toReal /
            ((aDist a).toReal * ((bKernel a).bind (cKernel a) c).toReal)) := by
    rw [condEntropyRVReal_def, condEntropyReal_def]
    rw [show (P.map fun ω ↦ (C ω, A ω)).snd = P.map A from
      Measure.snd_map_prodMk₀ hC]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hAsing : (P.map A).real {a} = (aDist a).toReal := by
      rw [Measure.real_def,
        Measure.map_apply (measurable_of_countable A) (measurableSet_singleton a),
        PMF.toMeasure_apply_fintype,
        ENNReal.toReal_sum (fun ω _ ↦ ne_top_of_le_ne_top (PMF.apply_ne_top _ _)
          (Set.indicator_le_self _ _ _)),
        Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Fintype.sum_prod_type]
        have hbterm : ∀ b : β, ∑ c : γ,
            ((A ⁻¹' {a}).indicator (tripleJointPMF aDist bKernel cKernel) (a, b, c)).toReal =
            (aDist a).toReal * (bKernel a b).toReal := fun b ↦ by
          calc ∑ c : γ,
                ((A ⁻¹' {a}).indicator (tripleJointPMF aDist bKernel cKernel) (a, b, c)).toReal
              = ∑ c : γ,
                  ((aDist a).toReal * (bKernel a b).toReal) * (cKernel a b c).toReal := by
                  refine Finset.sum_congr rfl fun c _ ↦ ?_
                  simp [A, ENNReal.toReal_mul, mul_assoc]
            _ = (aDist a).toReal * (bKernel a b).toReal := by
                  rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
        simp_rw [hbterm, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hnot : (a', x) ∉ A ⁻¹' {a} := by simp [A, ha']
        simp [Set.indicator_of_notMem hnot]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    have hmap_sing : ∀ c : γ, (P.map fun ω ↦ (C ω, A ω)).real {(c, a)} =
        (aDist a).toReal * ((bKernel a).bind (cKernel a) c).toReal := fun c ↦ by
      rw [Measure.real_def,
        Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      exact toReal_tripleJoint_sum_ab aDist bKernel cKernel a c
    simp_rw [hAsing, hmap_sing]
    have hlog_eq : ∀ c : γ,
        (aDist a).toReal * ((bKernel a).bind (cKernel a) c).toReal *
          Real.log ((aDist a).toReal /
            ((aDist a).toReal * ((bKernel a).bind (cKernel a) c).toReal)) =
        ∑ b : β, (aDist a).toReal * (bKernel a b).toReal * (cKernel a b c).toReal *
          Real.log ((aDist a).toReal /
            ((aDist a).toReal * ((bKernel a).bind (cKernel a) c).toReal)) := fun c ↦ by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun b _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      simp_rw [ENNReal.toReal_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    simp_rw [hlog_eq]
    rw [Finset.sum_comm]
  have hCBA_eq : condEntropyRVReal C (fun ω ↦ (B ω, A ω)) P =
      ∑ a : α, ∑ b : β, ∑ c : γ,
        (aDist a).toReal * (bKernel a b).toReal * (cKernel a b c).toReal *
          Real.log (((aDist a).toReal * (bKernel a b).toReal) /
            ((aDist a).toReal * (bKernel a b).toReal * (cKernel a b c).toReal)) := by
    rw [condEntropyRVReal_def, condEntropyReal_def]
    rw [show (P.map fun ω ↦ (C ω, (B ω, A ω))).snd = P.map (fun ω ↦ (B ω, A ω)) from
      Measure.snd_map_prodMk₀ hC]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl
      fun c _ ↦ ?_
    have hBA : (P.map fun ω ↦ (B ω, A ω)).real {(b, a)} =
        (aDist a).toReal * (bKernel a b).toReal := by
      rw [Measure.real_def,
        Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
        PMF.toMeasure_apply_fintype,
        ENNReal.toReal_sum (fun ω _ ↦ ne_top_of_le_ne_top (PMF.apply_ne_top _ _)
          (Set.indicator_le_self _ _ _)),
        Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
        · calc ∑ c' : γ, (((fun ω ↦ (B ω, A ω)) ⁻¹' {(b, a)}).indicator
                (tripleJointPMF aDist bKernel cKernel) (a, b, c')).toReal
              = ∑ c' : γ, ((aDist a).toReal * (bKernel a b).toReal) * (cKernel a b c').toReal := by
                  refine Finset.sum_congr rfl fun c' _ ↦ ?_
                  simp [B, A, ENNReal.toReal_mul, mul_assoc]
            _ = (aDist a).toReal * (bKernel a b).toReal := by
                  rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
        · intro b' _ hb'
          refine Finset.sum_eq_zero fun c' _ ↦ ?_
          have hnot : (a, b', c') ∉ (fun ω ↦ (B ω, A ω)) ⁻¹' {(b, a)} := by simp [B, hb']
          simp [Set.indicator_of_notMem hnot]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hnot : (a', x) ∉ (fun ω ↦ (B ω, A ω)) ⁻¹' {(b, a)} := by simp [A, ha']
        simp [Set.indicator_of_notMem hnot]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    have hCBA : (P.map fun ω ↦ (C ω, (B ω, A ω))).real {(c, (b, a))} =
        (aDist a).toReal * (bKernel a b).toReal * (cKernel a b c).toReal := by
      rw [Measure.real_def,
        Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
        PMF.toMeasure_apply_fintype,
        ENNReal.toReal_sum (fun ω _ ↦ ne_top_of_le_ne_top (PMF.apply_ne_top _ _)
          (Set.indicator_le_self _ _ _)),
        Finset.sum_eq_single (a, b, c)]
      · simp [A, B, C, ENNReal.toReal_mul, mul_assoc]
      · rintro ⟨a', b', c'⟩ _ hne
        have hnot : (a', b', c') ∉ (fun ω ↦ (C ω, B ω, A ω)) ⁻¹' {(c, b, a)} := by
          intro hmem
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, C, B, A] at hmem
          exact hne (by rcases hmem with ⟨hc, hb, ha⟩; subst ha hb hc; rfl)
        simp [Set.indicator_of_notMem hnot]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [hBA, hCBA]
  rw [hCA_eq, hCBA_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases ha0 : aDist a = 0
  · simp [ha0]
  by_cases hb0 : bKernel a b = 0
  · simp [hb0]
  have hfin : klDiv (cKernel a b).toMeasure ((bKernel a).bind (cKernel a)).toMeasure ≠ ∞ :=
    klDiv_le_bind_ne_top (bKernel a) (cKernel a) hb0
  rw [toReal_klDiv_pmf_eq_sum _ _ hfin, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc0 : cKernel a b c = 0
  · simp [hc0]
  have ha_pos : 0 < (aDist a).toReal := ENNReal.toReal_pos ha0 (PMF.apply_ne_top _ _)
  have hb_pos : 0 < (bKernel a b).toReal := ENNReal.toReal_pos hb0 (PMF.apply_ne_top _ _)
  have hc_pos : 0 < (cKernel a b c).toReal := ENNReal.toReal_pos hc0 (PMF.apply_ne_top _ _)
  have hmarg_pos : 0 < ((bKernel a).bind (cKernel a) c).toReal := by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun b' _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    refine Finset.sum_pos' (fun b' _ ↦ ENNReal.toReal_nonneg) ⟨b, Finset.mem_univ b, ?_⟩
    rw [ENNReal.toReal_mul]
    exact mul_pos hb_pos hc_pos
  set pa := (aDist a).toReal
  set pb := (bKernel a b).toReal
  set pc := (cKernel a b c).toReal
  set pm := ((bKernel a).bind (cKernel a) c).toReal
  have hlog : Real.log (pa / (pa * pm)) - Real.log ((pa * pb) / (pa * pb * pc)) =
      Real.log (pc / pm) := by
    have h1 : pa / (pa * pm) = pm⁻¹ := by field_simp [ha_pos.ne', hmarg_pos.ne']
    have h2 : (pa * pb) / (pa * pb * pc) = pc⁻¹ := by
      field_simp [ha_pos.ne', hb_pos.ne', hc_pos.ne']
    rw [h1, h2, Real.log_inv, Real.log_inv, Real.log_div hc_pos.ne' hmarg_pos.ne']
    ring
  rw [← mul_sub, hlog, mul_assoc]

/-- Non-negativity of the general three-variable Bayesian accuracy gap via convexity of $\max$. -/
theorem bayesAccuracyGap_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Finite γ]
    [Nonempty γ] (aDist : PMF α) (bKernel : α → PMF β) (cKernel : α → β → PMF γ) :
    0 ≤ (∑ a : α, ∑ b : β, (aDist a).toReal * (bKernel a b).toReal *
          ⨆ c : γ, (cKernel a b c).toReal) -
        ∑ a : α, (aDist a).toReal * ⨆ c : γ, ((bKernel a).bind (cKernel a) c).toReal := by
  let _ := Fintype.ofFinite γ
  rw [sub_nonneg]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hinner : ⨆ c : γ, ((bKernel a).bind (cKernel a) c).toReal ≤
      ∑ b : β, (bKernel a b).toReal * ⨆ c : γ, (cKernel a b c).toReal := by
    refine ciSup_le fun c ↦ ?_
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun b _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [ENNReal.toReal_mul]
    let fc : γ → ℝ := fun c' ↦ (cKernel a b c').toReal
    have hbdd : BddAbove (Set.range fc) := Set.Finite.bddAbove (Set.finite_range fc)
    exact mul_le_mul_of_nonneg_left (le_ciSup hbdd c) ENNReal.toReal_nonneg
  calc (aDist a).toReal * ⨆ c : γ, ((bKernel a).bind (cKernel a) c).toReal
      ≤ (aDist a).toReal * ∑ b : β, (bKernel a b).toReal * ⨆ c : γ, (cKernel a b c).toReal :=
        mul_le_mul_of_nonneg_left hinner ENNReal.toReal_nonneg
    _ = ∑ b : β, (aDist a).toReal * (bKernel a b).toReal * ⨆ c : γ, (cKernel a b c).toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- Upper bound on the general three-variable Bayesian accuracy gap:
$\mathrm{Acc}^\star(A, B) - \mathrm{Acc}^\star(A) \le \sqrt{2 I(C; B \mid A)}$. -/
theorem bayesAccuracyGap_le_sqrt_two_cmi {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty γ] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (aDist : PMF α) (bKernel : α → PMF β) (cKernel : α → β → PMF γ) :
    (∑ a : α, ∑ b : β, (aDist a).toReal * (bKernel a b).toReal *
        ⨆ c : γ, (cKernel a b c).toReal) -
      ∑ a : α, (aDist a).toReal * ⨆ c : γ, ((bKernel a).bind (cKernel a) c).toReal ≤
    Real.sqrt (2 * condMutualInfoRVReal (fun ω : α × β × γ ↦ ω.2.2) (fun ω ↦ ω.2.1)
      (fun ω ↦ ω.1) (tripleJointPMF aDist bKernel cKernel).toMeasure) := by
  have hdiff_eq :
      (∑ a : α, ∑ b : β, (aDist a).toReal * (bKernel a b).toReal *
          ⨆ c : γ, (cKernel a b c).toReal) -
        ∑ a : α, (aDist a).toReal * ⨆ c : γ, ((bKernel a).bind (cKernel a) c).toReal =
      ∑ a : α, ∑ b : β, (aDist a).toReal * (bKernel a b).toReal *
        ((⨆ c : γ, (cKernel a b c).toReal) -
          ⨆ c : γ, ((bKernel a).bind (cKernel a) c).toReal) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  have hpoint_l1 : ∀ (p q : PMF γ),
      (⨆ c : γ, (p c).toReal) - (⨆ c : γ, (q c).toReal) ≤
        ∑ c : γ, |(p c).toReal - (q c).toReal| := fun p q ↦ by
    rw [← apply_pmfArgmax_eq_ciSup p, ← apply_pmfArgmax_eq_ciSup q]
    let c₀ := pmfArgmax p
    calc (p c₀).toReal - (q (pmfArgmax q)).toReal
        ≤ (p c₀).toReal - (q c₀).toReal := sub_le_sub_left (le_apply_pmfArgmax q c₀) _
      _ ≤ |(p c₀).toReal - (q c₀).toReal| := le_abs_self _
      _ ≤ ∑ c : γ, |(p c).toReal - (q c).toReal| :=
        Finset.single_le_sum (f := fun c ↦ |(p c).toReal - (q c).toReal|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c₀)
  have hstep1 :
      (∑ a : α, ∑ b : β, (aDist a).toReal * (bKernel a b).toReal *
          ⨆ c : γ, (cKernel a b c).toReal) -
        ∑ a : α, (aDist a).toReal * ⨆ c : γ, ((bKernel a).bind (cKernel a) c).toReal ≤
      ∑ a : α, ∑ b : β, (aDist a).toReal * (bKernel a b).toReal *
        Real.sqrt (2 * (klDiv (cKernel a b).toMeasure
          ((bKernel a).bind (cKernel a)).toMeasure).toReal) := by
    rw [hdiff_eq]
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    by_cases hb0 : bKernel a b = 0
    · simp [hb0]
    · have hfin := klDiv_le_bind_ne_top (bKernel a) (cKernel a) hb0
      exact mul_le_mul_of_nonneg_left
        ((hpoint_l1 _ _).trans (sum_abs_sub_le_sqrt_two_klDiv _ _ hfin))
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hstep2 :
      (∑ a : α, ∑ b : β, (aDist a).toReal * (bKernel a b).toReal *
          Real.sqrt (2 * (klDiv (cKernel a b).toMeasure
            ((bKernel a).bind (cKernel a)).toMeasure).toReal)) ^ 2 ≤
      2 * condMutualInfoRVReal (fun ω : α × β × γ ↦ ω.2.2) (fun ω ↦ ω.2.1)
        (fun ω ↦ ω.1) (tripleJointPMF aDist bKernel cKernel).toMeasure := by
    let w : α × β → ℝ := fun p ↦ (aDist p.1).toReal * (bKernel p.1 p.2).toReal
    let f : α × β → ℝ := fun p ↦
      2 * (klDiv (cKernel p.1 p.2).toMeasure ((bKernel p.1).bind (cKernel p.1)).toMeasure).toReal
    have hw_nn : ∀ p : α × β, 0 ≤ w p := fun p ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hf_nn : ∀ p : α × β, 0 ≤ f p := fun p ↦
      mul_nonneg zero_le_two ENNReal.toReal_nonneg
    have hsum_w : ∑ p : α × β, w p = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [w, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
      exact aDist.sum_toReal_eq_one
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × β))
      (fun p ↦ Real.sqrt (w p)) (fun p ↦ Real.sqrt (w p) * Real.sqrt (f p))
    have hL : ∑ p : α × β, Real.sqrt (w p) * (Real.sqrt (w p) * Real.sqrt (f p)) =
        ∑ a : α, ∑ b : β, (aDist a).toReal * (bKernel a b).toReal *
          Real.sqrt (2 * (klDiv (cKernel a b).toMeasure
            ((bKernel a).bind (cKernel a)).toMeasure).toReal) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn (a, b))]
    have hR1 : ∑ p : α × β, Real.sqrt (w p) ^ 2 = 1 := by
      simpa only [Real.sq_sqrt (hw_nn _)] using hsum_w
    have hR2 : ∑ p : α × β, (Real.sqrt (w p) * Real.sqrt (f p)) ^ 2 =
        2 * condMutualInfoRVReal (fun ω : α × β × γ ↦ ω.2.2) (fun ω ↦ ω.2.1)
          (fun ω ↦ ω.1) (tripleJointPMF aDist bKernel cKernel).toMeasure := by
      rw [condMutualInfoRVReal_triple_eq_sum_klDiv, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hw_nn _), Real.sq_sqrt (hf_nn _)]
      dsimp only [w, f]
      ring
    rw [hL, hR1, one_mul, hR2] at hcs
    exact hcs
  exact hstep1.trans (Real.le_sqrt_of_sq_le hstep2)

end TotalVariationAndBayesianGap

end Papers.arxiv_2602_18297

end

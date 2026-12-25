module

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.Renyi.Entropy

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import PaperLib.Compat.KullbackLeibler
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Shannon Entropy, Cross-Entropy, Concavity, and Grouping Calculus

Discrete Shannon entropy on measures, `PMF`, and random variables, cross-entropy, Gibbs'
inequality, uniform maximum entropy, strict concavity, Jensen–Shannon mixture defect, pushforward
contraction, and Shannon's partition grouping axiom.

## Main declarations

- `PMF.uniformFintype`, `PMF.mix`, `PMF.fiberCond`, `shannonEntropy`, `shannonEntropyReal`,
  `pmfShannonEntropyReal`, `shannonEntropyRV`, `shannonEntropyRVReal`, `pmfCrossEntropy`,
  `discreteKLDiv`, `discreteKLDiv_eq_sum`, `discreteKLDiv_nonneg`.
- `pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv`, `pmfShannonEntropy_le_pmfCrossEntropy`,
  `pmfCrossEntropy_eq_pmfShannonEntropy_iff`, `pmfShannonEntropyReal_eq_log_card_iff`,
  `shannonEntropyReal_eq_log_card_iff`.
- `pmfShannonEntropyReal_mix_sub_eq`, `pmfShannonEntropyReal_midpoint_sub_eq_jensenShannonDiv`,
  `add_mul_pmfShannonEntropyReal_le_mix`, `pmfShannonEntropyReal_mix_le_add_binEntropy`,
  `add_mul_pmfShannonEntropyReal_eq_mix_iff`.
- `pmfShannonEntropyReal_grouping`, `pmfShannonEntropyReal_map_le`,
  `pmfShannonEntropyReal_map_eq_iff`, `shannonEntropyReal_map_le`, `shannonEntropyRVReal_comp_le`.

## References

* Seyyed Ali Hashemi, Marco Mondelli, Arman Fazeli, Alexander Vardy, John Cioffi, et al.,
  *Parallelism versus Latency in Simplified Successive-Cancellation Decoding of Polar Codes*,
  arXiv:2012.13378 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace PMF
section UniformAndMixture

variable {X Y : Type*}

/-- Uniform probability mass function on a finite nonempty type `X` with mass `(|X|)⁻¹`. -/
def uniformFintype (X : Type*) [Fintype X] [Nonempty X] : PMF X :=
  PMF.ofFintype (fun _ ↦ (Fintype.card X : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

/-- Definitional unfolding of `PMF.uniformFintype`. -/
lemma uniformFintype_def (X : Type*) [Fintype X] [Nonempty X] :
    uniformFintype X = PMF.ofFintype (fun _ ↦ (Fintype.card X : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)]) := rfl

/-- Every element of `X` has mass `(|X|)⁻¹` under `PMF.uniformFintype X`. -/
@[simp, grind =] lemma uniformFintype_apply [Fintype X] [Nonempty X] (x : X) :
    uniformFintype X x = (Fintype.card X : ℝ≥0∞)⁻¹ := rfl

/-- The support of `PMF.uniformFintype X` is `Set.univ`. -/
@[simp] lemma support_uniformFintype (X : Type*) [Fintype X] [Nonempty X] :
    (uniformFintype X).support = Set.univ := by ext x; simp [ENNReal.natCast_ne_top]

/-- Convex mixture `a p + b q` of `p, q : PMF X` for `a, b : ℝ≥0` with `a + b = 1`. -/
def mix {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF X) : PMF X :=
  ⟨fun x ↦ (a : ℝ≥0∞) * p x + (b : ℝ≥0∞) * q x, ENNReal.summable.hasSum_iff.2 <| by
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, p.tsum_coe, q.tsum_coe,
      mul_one, mul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩

/-- Definitional unfolding of `PMF.mix`. -/
lemma mix_def {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF X) :
    (p.mix hab q : X → ℝ≥0∞) = fun x ↦ (a : ℝ≥0∞) * p x + (b : ℝ≥0∞) * q x := rfl

/-- Pointwise evaluation of `p.mix hab q` at `x`. -/
@[simp, grind =] lemma mix_apply {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF X) (x : X) :
    p.mix hab q x = (a : ℝ≥0∞) * p x + (b : ℝ≥0∞) * q x := rfl

/-- For strictly positive weights `a, b > 0`, `(p.mix hab q).support = p.support ∪ q.support`. -/
@[simp] lemma support_mix {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (p q : PMF X) :
    (p.mix hab q).support = p.support ∪ q.support := by
  ext x
  simp only [PMF.mem_support_iff, mix_apply, Set.mem_union, ne_eq, add_eq_zero, mul_eq_zero,
    ENNReal.coe_eq_zero, ha.ne', hb.ne', false_or]; tauto

/-- Converting `p.mix hab q` to a measure commutes with convex combination of measures. -/
theorem toMeasure_mix [MeasurableSpace X] {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF X) :
    (p.mix hab q).toMeasure = a • p.toMeasure + b • q.toMeasure := by
  ext s hs
  rw [(p.mix hab q).toMeasure_apply hs, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply, p.toMeasure_apply hs, q.toMeasure_apply hs, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  exact tsum_congr fun x ↦ by by_cases hxs : x ∈ s <;> simp [hxs]

/-- Normalized conditional `PMF` of `p` on the fiber `f ⁻¹' {y}` when `p.map f y ≠ 0`. -/
def fiberCond (p : PMF X) (f : X → Y) (y : Y) (hy : p.map f y ≠ 0) : PMF X :=
  p.filter (f ⁻¹' {y}) (by
    obtain ⟨x, hx, hfx⟩ := (PMF.mem_support_map_iff f p y).1 (((p.map f).mem_support_iff y).2 hy)
    exact ⟨x, hfx, hx⟩)

/-- Definitional unfolding of `PMF.fiberCond` in terms of `PMF.filter`. -/
lemma fiberCond_def (p : PMF X) (f : X → Y) (y : Y) (hy : p.map f y ≠ 0) :
    p.fiberCond f y hy = p.filter (f ⁻¹' {y}) (by
      obtain ⟨x, hx, hfx⟩ := (PMF.mem_support_map_iff f p y).1 (((p.map f).mem_support_iff y).2 hy)
      exact ⟨x, hfx, hx⟩) := rfl

/-- Pointwise evaluation of `p.fiberCond f y hy` as normalized fiber mass. -/
@[simp, grind =] lemma fiberCond_apply (p : PMF X) (f : X → Y) (y : Y) (hy : p.map f y ≠ 0)
    (x : X) : p.fiberCond f y hy x = (f ⁻¹' {y}).indicator p x * (p.map f y)⁻¹ := by
  rw [fiberCond_def, PMF.filter_apply]; congr 2; classical
  rw [PMF.map_apply]
  exact tsum_congr fun a ↦ by by_cases ha : f a = y <;> [simp [ha]; simp [ha, Ne.symm ha]]

/-- The support of `p.fiberCond f y hy` is `f ⁻¹' {y} ∩ p.support`. -/
@[simp] lemma support_fiberCond (p : PMF X) (f : X → Y) (y : Y) (hy : p.map f y ≠ 0) :
    (p.fiberCond f y hy).support = f ⁻¹' {y} ∩ p.support := PMF.support_filter _

end UniformAndMixture
end PMF

namespace InformationTheory
section DefinitionsAndBasicAPI

variable {X Y Ω : Type*}

/-- Discrete Shannon entropy $H(\mu) = \sum_{x \in X} \max(0, -\mu(\{x\}) \log \mu(\{x\}))
\in [0, \infty]$ of a measure $\mu$ on a measurable space $X$. -/
def shannonEntropy [MeasurableSpace X] (μ : Measure X) : ℝ≥0∞ :=
  ∑' x : X, ENNReal.ofReal (Real.negMulLog (μ.real {x}))

/-- Definitional unfolding of `shannonEntropy`. -/
lemma shannonEntropy_def [MeasurableSpace X] (μ : Measure X) :
    shannonEntropy μ = ∑' x : X, ENNReal.ofReal (Real.negMulLog (μ.real {x})) := rfl

/-- Discrete Shannon entropy of the zero measure vanishes. -/
@[simp, grind =] theorem shannonEntropy_zero [MeasurableSpace X] :
    shannonEntropy (0 : Measure X) = 0 := by simp [shannonEntropy_def]

/-- Discrete Shannon entropy of a Dirac measure on a measurable singleton space vanishes. -/
@[simp, grind =] theorem shannonEntropy_dirac [MeasurableSpace X] [MeasurableSingletonClass X]
    (a : X) : shannonEntropy (Measure.dirac a) = 0 := by
  rw [shannonEntropy_def]
  refine (tsum_congr fun x ↦ ?_).trans tsum_zero
  by_cases hx : x = a
  · subst hx; simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton x)]
  · have hax : a ∉ ({x} : Set X) := by simp [Ne.symm hx]
    simp [Measure.real, Measure.dirac_apply' a (measurableSet_singleton x), hax]

/-- On a measurable singleton space, `shannonEntropy p.toMeasure` equals `pmfShannonEntropy p`. -/
theorem shannonEntropy_toMeasure [MeasurableSpace X] [MeasurableSingletonClass X] (p : PMF X) :
    shannonEntropy p.toMeasure = pmfShannonEntropy p := by
  rw [shannonEntropy_def, pmfShannonEntropy_def]
  exact tsum_congr fun x ↦ by
    rw [Measure.real, p.toMeasure_apply_singleton x (measurableSet_singleton x), Real.negMulLog]

/-- Real-valued discrete Shannon entropy $H_{\mathbb{R}}(\mu) =
\sum_{x \in X} -\mu(\{x\}) \log \mu(\{x\})$ of a measure $\mu$ on a finite measurable space $X$. -/
def shannonEntropyReal [Fintype X] [MeasurableSpace X] (μ : Measure X) : ℝ :=
  ∑ x : X, Real.negMulLog (μ.real {x})

/-- Definitional unfolding of `shannonEntropyReal`. -/
lemma shannonEntropyReal_def [Fintype X] [MeasurableSpace X] (μ : Measure X) :
    shannonEntropyReal μ = ∑ x : X, Real.negMulLog (μ.real {x}) := rfl

/-- Real-valued discrete Shannon entropy of the zero measure vanishes. -/
@[simp, grind =] theorem shannonEntropyReal_zero [Fintype X] [MeasurableSpace X] :
    shannonEntropyReal (0 : Measure X) = 0 := by simp [shannonEntropyReal_def]

/-- Real-valued discrete Shannon entropy of a Dirac point mass vanishes. -/
@[simp, grind =] theorem shannonEntropyReal_dirac [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (a : X) : shannonEntropyReal (Measure.dirac a) = 0 := by
  rw [shannonEntropyReal_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : x = a
  · subst hx; simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton x)]
  · have hax : a ∉ ({x} : Set X) := by simp [Ne.symm hx]
    simp [Measure.real, Measure.dirac_apply' a (measurableSet_singleton x), hax]

private lemma measureReal_singleton_le_one [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (x : X) : μ.real {x} ≤ 1 := by
  have h := measureReal_mono (μ := μ) (Set.subset_univ ({x} : Set X)); rwa [probReal_univ] at h

/-- Real-valued Shannon entropy of a probability measure on a finite space is nonnegative. -/
theorem shannonEntropyReal_nonneg [Fintype X] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] : 0 ≤ shannonEntropyReal μ :=
  Finset.sum_nonneg fun x _ ↦
    Real.negMulLog_nonneg measureReal_nonneg (measureReal_singleton_le_one μ x)

/-- For a probability measure `μ` on a finite space,
`shannonEntropy μ = ENNReal.ofReal (shannonEntropyReal μ)`. -/
theorem shannonEntropy_eq_ofReal_shannonEntropyReal [Fintype X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    shannonEntropy μ = ENNReal.ofReal (shannonEntropyReal μ) := by
  rw [shannonEntropy_def, tsum_fintype, shannonEntropyReal_def,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      Real.negMulLog_nonneg measureReal_nonneg (measureReal_singleton_le_one μ x)]

/-- Real-valued discrete Shannon entropy $H_{\mathbb{R}}(p) = \sum_{x \in X} -p(x) \log p(x)$ of a
probability mass function $p$ on a finite type $X$. -/
def pmfShannonEntropyReal [Fintype X] (p : PMF X) : ℝ :=
  ∑ x : X, Real.negMulLog (p x).toReal

/-- Definitional unfolding of `pmfShannonEntropyReal`. -/
lemma pmfShannonEntropyReal_def [Fintype X] (p : PMF X) :
    pmfShannonEntropyReal p = ∑ x : X, Real.negMulLog (p x).toReal := rfl

/-- Real-valued Shannon entropy of `PMF.pure a` vanishes. -/
@[simp, grind =] theorem pmfShannonEntropyReal_pure [Fintype X] (a : X) :
    pmfShannonEntropyReal (PMF.pure a) = 0 := by
  rw [pmfShannonEntropyReal_def]
  exact Finset.sum_eq_zero fun x _ ↦ by by_cases hx : x = a <;> simp [PMF.pure_apply, hx]

/-- Real-valued Shannon entropy of a probability mass function on a finite type is nonnegative. -/
theorem pmfShannonEntropyReal_nonneg [Fintype X] (p : PMF X) : 0 ≤ pmfShannonEntropyReal p :=
  Finset.sum_nonneg fun x _ ↦ Real.negMulLog_nonneg ENNReal.toReal_nonneg
    (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x))

/-- On a finite singleton space, `shannonEntropyReal p.toMeasure = pmfShannonEntropyReal p`. -/
@[simp] theorem shannonEntropyReal_toMeasure [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) :
    shannonEntropyReal p.toMeasure = pmfShannonEntropyReal p := by
  rw [shannonEntropyReal_def, pmfShannonEntropyReal_def]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Measure.real, p.toMeasure_apply_singleton x (measurableSet_singleton x)]

/-- On a finite type, `pmfShannonEntropy p` equals `ENNReal.ofReal (pmfShannonEntropyReal p)`. -/
theorem pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal [Fintype X] (p : PMF X) :
    pmfShannonEntropy p = ENNReal.ofReal (pmfShannonEntropyReal p) := by
  rw [pmfShannonEntropy_fintype, pmfShannonEntropyReal_def]; rfl

/-- On a finite type, `(pmfShannonEntropy p).toReal = pmfShannonEntropyReal p`. -/
@[simp] theorem toReal_pmfShannonEntropy [Fintype X] (p : PMF X) :
    (pmfShannonEntropy p).toReal = pmfShannonEntropyReal p := by
  rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    ENNReal.toReal_ofReal (pmfShannonEntropyReal_nonneg p)]

/-- On a finite type, `pmfShannonEntropyReal p = 0` iff `p` is a Dirac point mass. -/
@[simp, grind =] theorem pmfShannonEntropyReal_eq_zero_iff [Fintype X] (p : PMF X) :
    pmfShannonEntropyReal p = 0 ↔ ∃ a : X, p = PMF.pure a := by
  rw [← pmfRenyiEntropy_eq_zero_iff 1 p, pmfRenyiEntropy_one,
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, ENNReal.ofReal_eq_zero,
    le_antisymm_iff, and_iff_left (pmfShannonEntropyReal_nonneg p)]

/-- For a probability measure $\mu$ on a finite measurable singleton space $X$,
$H_{\mathbb{R}}(\mu) = 0$ if and only if $\mu$ is a Dirac measure at some point $a \in X$. -/
theorem shannonEntropyReal_eq_zero_iff [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] :
    shannonEntropyReal μ = 0 ↔ ∃ a : X, μ = Measure.dirac a := by
  rw [← μ.toPMF_toMeasure, shannonEntropyReal_toMeasure, pmfShannonEntropyReal_eq_zero_iff]
  exact exists_congr fun a ↦ by rw [← PMF.toMeasure_inj, μ.toPMF_toMeasure, PMF.toMeasure_pure]

/-- Extended discrete Shannon entropy $H_P(X) = H(X_\# P) \in [0, \infty]$ of $X : \Omega \to Y$
under a measure $P$ on $\Omega$. -/
def shannonEntropyRV [MeasurableSpace Ω] [MeasurableSpace Y] (X : Ω → Y) (P : Measure Ω) : ℝ≥0∞ :=
  shannonEntropy (P.map X)

/-- Definitional unfolding of `shannonEntropyRV`. -/
lemma shannonEntropyRV_def [MeasurableSpace Ω] [MeasurableSpace Y] (X : Ω → Y) (P : Measure Ω) :
    shannonEntropyRV X P = shannonEntropy (P.map X) := rfl

/-- Extended Shannon entropy of a constant random variable under a probability measure vanishes. -/
@[simp] theorem shannonEntropyRV_const [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (c : Y) (P : Measure Ω) [IsProbabilityMeasure P] :
    shannonEntropyRV (fun _ : Ω ↦ c) P = 0 := by
  rw [shannonEntropyRV_def, Measure.map_const, measure_univ, one_smul, shannonEntropy_dirac]

/-- Real-valued discrete Shannon entropy $H_{P,\mathbb{R}}(X) = H_{\mathbb{R}}(X_\# P)$ of
$X : \Omega \to Y$ into a finite measurable space $Y$ under a measure $P$ on $\Omega$. -/
def shannonEntropyRVReal [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y]
    (X : Ω → Y) (P : Measure Ω) : ℝ := shannonEntropyReal (P.map X)

/-- Definitional unfolding of `shannonEntropyRVReal`. -/
lemma shannonEntropyRVReal_def [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y]
    (X : Ω → Y) (P : Measure Ω) : shannonEntropyRVReal X P = shannonEntropyReal (P.map X) := rfl

/-- Real-valued Shannon entropy of a constant random variable under a probability measure. -/
@[simp] theorem shannonEntropyRVReal_const [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (c : Y) (P : Measure Ω) [IsProbabilityMeasure P] :
    shannonEntropyRVReal (fun _ : Ω ↦ c) P = 0 := by
  rw [shannonEntropyRVReal_def, Measure.map_const, measure_univ, one_smul, shannonEntropyReal_dirac]

private lemma map_equiv_measureReal_singleton [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (e : X ≃ᵐ Y) (μ : Measure X) (y : Y) :
    (μ.map e).real {y} = μ.real {e.symm y} := by
  have hpre : e ⁻¹' ({y} : Set Y) = {e.symm y} := by ext x; simp [e.eq_symm_apply]
  rw [Measure.real, Measure.real, Measure.map_apply e.measurable (measurableSet_singleton y), hpre]

/-- Extended Shannon entropy is invariant under pushforward along a measurable equivalence. -/
theorem shannonEntropy_map_equiv [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (e : X ≃ᵐ Y) (μ : Measure X) :
    shannonEntropy (μ.map e) = shannonEntropy μ := by
  rw [shannonEntropy_def, shannonEntropy_def]; simp_rw [map_equiv_measureReal_singleton e μ]
  exact e.toEquiv.symm.tsum_eq fun x ↦ ENNReal.ofReal (Real.negMulLog (μ.real {x}))

/-- Real-valued Shannon entropy is invariant under pushforward along a measurable equivalence. -/
theorem shannonEntropyReal_map_equiv [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (e : X ≃ᵐ Y) (μ : Measure X) :
    shannonEntropyReal (μ.map e) = shannonEntropyReal μ := by
  rw [shannonEntropyReal_def, shannonEntropyReal_def]; simp_rw [map_equiv_measureReal_singleton e μ]
  exact e.toEquiv.symm.sum_comp fun x ↦ Real.negMulLog (μ.real {x})

/-- Real-valued random-variable Shannon entropy is invariant under measurable equivalences. -/
theorem shannonEntropyRVReal_comp_equiv {α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β] (e : α ≃ᵐ β)
    {U : Ω → α} {P : Measure Ω} (hU : AEMeasurable U P) :
    shannonEntropyRVReal (e ∘ U) P = shannonEntropyRVReal U P := by
  rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
    ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hU,
    shannonEntropyReal_map_equiv]

/-- Discrete cross-entropy $H_\times(p, q) = \sum_{x \in X} p(x) \log(1 / q(x)) \in [0, \infty]$
of `p` relative to `q` on an arbitrary type `X`. -/
def pmfCrossEntropy (p q : PMF X) : ℝ≥0∞ := ∑' x : X, p x * (-ENNReal.log (q x)).toENNReal

/-- Definitional unfolding of `pmfCrossEntropy`. -/
lemma pmfCrossEntropy_def (p q : PMF X) :
    pmfCrossEntropy p q = ∑' x : X, p x * (-ENNReal.log (q x)).toENNReal := rfl

/-- Cross-entropy of `PMF.pure a` relative to `q` equals `(-ENNReal.log (q a)).toENNReal`. -/
@[simp] theorem pmfCrossEntropy_pure_left (a : X) (q : PMF X) :
    pmfCrossEntropy (PMF.pure a) q = (-ENNReal.log (q a)).toENNReal := by
  classical
  rw [pmfCrossEntropy_def, tsum_eq_single a fun x hx ↦ by simp [PMF.pure_apply, hx]]
  simp [PMF.pure_apply]

private lemma crossEntropy_term_ofReal {p q : PMF X} {x : X} (hqx : q x ≠ 0) :
    p x * (-ENNReal.log (q x)).toENNReal =
      ENNReal.ofReal (-(p x).toReal * Real.log (q x).toReal) := by
  rw [ENNReal.log_pos_real hqx (q.apply_ne_top x), ← EReal.coe_neg, EReal.real_coe_toENNReal,
    show -(p x).toReal * Real.log (q x).toReal = (p x).toReal * (-Real.log (q x).toReal) by ring,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top x)]

/-- On a finite type `X`, whenever `p.support ⊆ q.support`, discrete cross-entropy equals
`ENNReal.ofReal (∑ x, -(p x).toReal * Real.log (q x).toReal)`. -/
theorem pmfCrossEntropy_fintype [Fintype X] {p q : PMF X} (hsub : p.support ⊆ q.support) :
    pmfCrossEntropy p q = ENNReal.ofReal (∑ x : X, -(p x).toReal * Real.log (q x).toReal) := by
  rw [pmfCrossEntropy_def, tsum_fintype]
  have hnn : ∀ x : X, 0 ≤ -(p x).toReal * Real.log (q x).toReal := fun x ↦ by
    by_cases hpx : p x = 0
    · simp [hpx]
    · have hqx : q x ≠ 0 := hsub ((p.mem_support_iff x).2 hpx)
      nlinarith [ENNReal.toReal_nonneg (a := p x),
        Real.log_nonpos (ENNReal.toReal_pos hqx (q.apply_ne_top x)).le
          (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one x))]
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x]
  exact Finset.sum_congr rfl fun x _ ↦ by
    by_cases hpx : p x = 0 <;>
      [simp [hpx]; exact crossEntropy_term_ofReal (hsub ((p.mem_support_iff x).2 hpx))]

end DefinitionsAndBasicAPI

section CrossEntropyAndUniform

variable {X : Type*}

/-- At $q = p$, discrete cross-entropy coincides with discrete Shannon entropy. -/
@[simp, grind =]
theorem pmfCrossEntropy_self (p : PMF X) : pmfCrossEntropy p p = pmfShannonEntropy p := by
  rw [pmfCrossEntropy_def, pmfShannonEntropy_def]
  exact tsum_congr fun x ↦ by
    by_cases hpx : p x = 0 <;> [simp [hpx]; exact crossEntropy_term_ofReal hpx]

private lemma pmf_ac_iff_support_subset [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) : p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support := by
  refine ⟨fun hac x hx ↦ ?_, fun hsub ↦ Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_⟩
  · rw [PMF.mem_support_iff] at hx ⊢
    intro hqx; apply hx
    have hq0 : q.toMeasure {x} = 0 := by
      rw [q.toMeasure_apply_singleton x (measurableSet_singleton x), hqx]
    have hp0 := hac hq0; rwa [p.toMeasure_apply_singleton x (measurableSet_singleton x)] at hp0
  · rw [p.toMeasure_apply hs]
    rw [q.toMeasure_apply hs, ENNReal.tsum_eq_zero] at hqs
    refine ENNReal.tsum_eq_zero.mpr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · have hqx : q x = 0 := by simpa [hxs] using hqs x
      have hpx : p x = 0 := by by_contra hne; exact (hsub ((p.mem_support_iff x).2 hne)) hqx
      simp [hxs, hpx]
    · simp [hxs]

private lemma pmf_lintegral_eq_tsum [MeasurableSpace X] [MeasurableSingletonClass X]
    (q : PMF X) (f : X → ℝ≥0∞) : ∫⁻ x, f x ∂q.toMeasure = ∑' x, q x * f x := by
  rw [← q.restrict_toMeasure_support, lintegral_countable f q.support_countable]
  have h1 : (∑' x : q.support, f x * q.toMeasure {x.val}) = ∑' x : q.support, q x.val * f x.val :=
    tsum_congr fun x ↦ by
      rw [q.toMeasure_apply_singleton x.val (measurableSet_singleton x.val), mul_comm]
  rw [h1]
  exact tsum_subtype_eq_of_support_subset (f := fun x ↦ q x * f x) fun x hx ↦ by
    rw [Function.mem_support] at hx
    exact (q.mem_support_iff x).2 fun hqx ↦ hx (by rw [hqx, zero_mul])

/-- **Unconditional cross-entropy decomposition**: on any measurable singleton space $X$,
$H_\times(p, q) = H_1(p) + D(P_p \Vert P_q)$ in $[0, \infty]$. -/
theorem pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    pmfCrossEntropy p q = pmfShannonEntropy p + klDiv p.toMeasure q.toMeasure := by
  by_cases hsub : p.support ⊆ q.support
  · rw [klDiv_eq_lintegral_klFun_of_ac ((pmf_ac_iff_support_subset p q).2 hsub),
      pmf_lintegral_eq_tsum]
    let ψ : X → ℝ := fun x ↦
      (p x).toReal * Real.log ((p x).toReal / (q x).toReal) + (q x).toReal - (p x).toReal
    have hterm : ∀ x : X, q x * ENNReal.ofReal (klFun (p.toMeasure.rnDeriv q.toMeasure x).toReal) =
        ENNReal.ofReal (ψ x) := fun x ↦ by
      by_cases hqx : q x = 0
      · have hpx : p x = 0 := by by_contra hne; exact (hsub ((p.mem_support_iff x).2 hne)) hqx
        simp [ψ, hqx, hpx]
      · have hq_meas : q.toMeasure {x} ≠ 0 := by
          rwa [q.toMeasure_apply_singleton x (measurableSet_singleton x)]
        have hrn : p.toMeasure.rnDeriv q.toMeasure x = p x / q x := by
          rw [Measure.rnDeriv_eq_measure_singleton_div hq_meas (measure_ne_top _ _),
            p.toMeasure_apply_singleton x (measurableSet_singleton x),
            q.toMeasure_apply_singleton x (measurableSet_singleton x)]
        have hv_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
        have hq_eq : q x * ENNReal.ofReal (klFun ((p x / q x).toReal)) =
            ENNReal.ofReal ((q x).toReal * klFun ((p x).toReal / (q x).toReal)) := by
          rw [ENNReal.toReal_div, ENNReal.ofReal_mul hv_pos.le,
            ENNReal.ofReal_toReal (q.apply_ne_top x)]
        rw [hrn, hq_eq]; congr 1; dsimp only [ψ]; rw [klFun_apply]; have := hv_pos.ne'; field_simp
    simp_rw [hterm]
    have hpsi_nn : ∀ x : X, 0 ≤ ψ x := fun x ↦ by
      dsimp only [ψ]
      by_cases hv0 : (q x).toReal = 0
      · have hq0 : q x = 0 :=
          ((ENNReal.toReal_eq_zero_iff (q x)).1 hv0).resolve_right (q.apply_ne_top x)
        have hp0 : p x = 0 := by by_contra hne; exact (hsub ((p.mem_support_iff x).2 hne)) hq0
        simp [hv0, hp0]
      · have hv_pos : 0 < (q x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hv0)
        have hkl := mul_nonneg hv_pos.le
          (klFun_nonneg (div_nonneg (ENNReal.toReal_nonneg (a := p x)) hv_pos.le))
        rw [klFun_apply] at hkl; have := hv_pos.ne'
        have hid : (q x).toReal * ((p x).toReal / (q x).toReal *
            Real.log ((p x).toReal / (q x).toReal) + 1 - (p x).toReal / (q x).toReal) =
            (p x).toReal * Real.log ((p x).toReal / (q x).toReal) +
              (q x).toReal - (p x).toReal := by field_simp
        linarith
    have hpoint : ∀ x : X, p x * (-ENNReal.log (q x)).toENNReal + q x =
        ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) + ENNReal.ofReal (ψ x) + p x :=
      fun x ↦ by
        by_cases hqx : q x = 0
        · have hpx : p x = 0 := by by_contra hne; exact (hsub ((p.mem_support_iff x).2 hne)) hqx
          simp [ψ, hqx, hpx]
        · have hv_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
          have hv_le1 : (q x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one x)
          have hu_nn : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
          have hu_le1 : (p x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
          have hsh_nn : 0 ≤ -(p x).toReal * Real.log (p x).toReal := by
            nlinarith [Real.log_nonpos hu_nn hu_le1]
          have hlhs : p x * (-ENNReal.log (q x)).toENNReal + q x =
              ENNReal.ofReal (-(p x).toReal * Real.log (q x).toReal + (q x).toReal) := by
            rw [crossEntropy_term_ofReal hqx, ENNReal.ofReal_add
              (by nlinarith [Real.log_nonpos hv_pos.le hv_le1]) hv_pos.le,
              ENNReal.ofReal_toReal (q.apply_ne_top x)]
          have hrhs : ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) +
              ENNReal.ofReal (ψ x) + p x =
              ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal + ψ x + (p x).toReal) := by
            rw [ENNReal.ofReal_add (add_nonneg hsh_nn (hpsi_nn x)) hu_nn,
              ENNReal.ofReal_add hsh_nn (hpsi_nn x), ENNReal.ofReal_toReal (p.apply_ne_top x)]
          rw [hlhs, hrhs]; congr 1; dsimp only [ψ]
          by_cases hu0 : (p x).toReal = 0 <;> [simp [hu0]; (rw [Real.log_div hu0 hv_pos.ne']; ring)]
    have hsum : (∑' x : X, (p x * (-ENNReal.log (q x)).toENNReal + q x)) =
        ∑' x : X, (ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) +
          ENNReal.ofReal (ψ x) + p x) := tsum_congr hpoint
    rw [ENNReal.tsum_add, q.tsum_coe, ENNReal.tsum_add, ENNReal.tsum_add, p.tsum_coe, ← pmfCrossEntropy_def,
      ← pmfShannonEntropy_def] at hsum
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 hsum
  · rw [klDiv_of_not_ac fun hac ↦ hsub ((pmf_ac_iff_support_subset p q).1 hac), add_top]
    obtain ⟨x₀, hx₀p, hx₀q⟩ := Set.not_subset.1 hsub
    have hterm_top : p x₀ * (-ENNReal.log (q x₀)).toENNReal = ∞ := by
      rw [(q.apply_eq_zero_iff x₀).2 hx₀q, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top,
        ENNReal.mul_top ((p.mem_support_iff x₀).1 hx₀p)]
    rw [pmfCrossEntropy_def]
    exact top_unique (hterm_top ▸ ENNReal.le_tsum (f := fun x ↦ p x * (-ENNReal.log (q x)).toENNReal) x₀)

/-- Measurable-space-free cross-entropy decomposition on an arbitrary type $X$. -/
theorem pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top (p q : PMF X) :
    pmfCrossEntropy p q =
      pmfShannonEntropy p + @klDiv X ⊤ (@PMF.toMeasure X ⊤ p) (@PMF.toMeasure X ⊤ q) :=
  @pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv X ⊤
    (@MeasurableSingletonClass.mk X ⊤ fun _ ↦ trivial) p q

/-- **Gibbs' cross-entropy inequality**: for all probability mass functions $p, q$ on any type $X$,
$H_1(p) \le H_\times(p, q)$. -/
theorem pmfShannonEntropy_le_pmfCrossEntropy (p q : PMF X) :
    pmfShannonEntropy p ≤ pmfCrossEntropy p q := by
  rw [pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top]; exact le_self_add

/-- **Equality in Gibbs' cross-entropy inequality**: when $H_1(p) < \infty$, one has
$H_\times(p, q) = H_1(p)$ if and only if $p = q$. -/
theorem pmfCrossEntropy_eq_pmfShannonEntropy_iff {p q : PMF X} (hp : pmfShannonEntropy p ≠ ∞) :
    pmfCrossEntropy p q = pmfShannonEntropy p ↔ p = q := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  rw [pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv]
  have hcancel : pmfShannonEntropy p + klDiv p.toMeasure q.toMeasure = pmfShannonEntropy p ↔
      klDiv p.toMeasure q.toMeasure = 0 := by
    conv_lhs => rw [← add_zero (pmfShannonEntropy p)]
    rw [add_assoc, zero_add, ENNReal.add_right_inj hp]
  rw [hcancel, klDiv_eq_zero_iff, PMF.toMeasure_inj]

/-- On a finite type $X$, `pmfShannonEntropyReal p ≤ Real.log (Fintype.card X)`. -/
theorem pmfShannonEntropyReal_le_log_card [Fintype X] (p : PMF X) :
    pmfShannonEntropyReal p ≤ Real.log (Fintype.card X) := by
  have hne : Nonempty X := p.support_nonempty.nonempty
  exact (ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos))).1 <|
    by simpa [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal] using
      pmfRenyiEntropy_le_log_card 1 p

private lemma pmfCrossEntropy_uniformFintype [Fintype X] [Nonempty X] (p : PMF X) :
    pmfCrossEntropy p (PMF.uniformFintype X) = ENNReal.ofReal (Real.log (Fintype.card X)) := by
  rw [pmfCrossEntropy_fintype (by simp)]; congr 1
  have hterm : ∀ x : X, -(p x).toReal * Real.log (PMF.uniformFintype X x).toReal =
      (p x).toReal * Real.log (Fintype.card X) := fun x ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Real.log_inv]; ring
  simp_rw [hterm, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]

/-- Extended Shannon entropy attains $\log |X|$ iff $p = \mathrm{uniformFintype}(X)$. -/
theorem pmfShannonEntropy_eq_log_card_iff [Fintype X] [Nonempty X] (p : PMF X) :
    pmfShannonEntropy p = ENNReal.ofReal (Real.log (Fintype.card X)) ↔
      p = PMF.uniformFintype X := by
  have hp_fin : pmfShannonEntropy p ≠ ∞ :=
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal p ▸ ENNReal.ofReal_ne_top
  rw [← pmfCrossEntropy_uniformFintype p, eq_comm,
    pmfCrossEntropy_eq_pmfShannonEntropy_iff hp_fin]

/-- Real-valued Shannon entropy attains $\log |X|$ iff $p = \mathrm{uniformFintype}(X)$. -/
theorem pmfShannonEntropyReal_eq_log_card_iff [Fintype X] [Nonempty X] (p : PMF X) :
    pmfShannonEntropyReal p = Real.log (Fintype.card X) ↔ p = PMF.uniformFintype X := by
  have hlog_nn : 0 ≤ Real.log (Fintype.card X) :=
    Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  rw [← pmfShannonEntropy_eq_log_card_iff p, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by
    have := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal (pmfShannonEntropyReal_nonneg p),
      ENNReal.toReal_ofReal hlog_nn] at this⟩

/-- For any probability measure $\mu$ on a finite measurable singleton space $X$,
$H_{\mathbb{R}}(\mu) \le \log |X|$. -/
theorem shannonEntropyReal_le_log_card [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] :
    shannonEntropyReal μ ≤ Real.log (Fintype.card X) := by
  rw [← μ.toPMF_toMeasure, shannonEntropyReal_toMeasure]
  exact pmfShannonEntropyReal_le_log_card μ.toPMF

/-- For a probability measure $\mu$ on a finite measurable singleton space $X$,
$H_{\mathbb{R}}(\mu) = \log |X|$ if and only if $\mu(\{x\}) = |X|^{-1}$ for every $x \in X$. -/
theorem shannonEntropyReal_eq_log_card_iff [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] :
    shannonEntropyReal μ = Real.log (Fintype.card X) ↔
      ∀ x : X, μ {x} = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  have _ : Nonempty X := nonempty_of_isProbabilityMeasure μ
  rw [← μ.toPMF_toMeasure, shannonEntropyReal_toMeasure, pmfShannonEntropyReal_eq_log_card_iff,
    PMF.ext_iff]
  exact forall_congr' fun x ↦ by
    rw [μ.toPMF_toMeasure, Measure.toPMF_apply, PMF.uniformFintype_apply]

end CrossEntropyAndUniform

section ConcavityAndGrouping

variable {X Y : Type*}

private lemma toReal_klDiv_pmf_eq_sum [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {r m : PMF X} (hsub : r.support ⊆ m.support) :
    (klDiv r.toMeasure m.toMeasure).toReal =
      ∑ x : X, (r x).toReal * Real.log ((r x).toReal / (m x).toReal) := by
  rw [toReal_klDiv_of_measure_eq ((pmf_ac_iff_support_subset r m).2 hsub) (by simp),
    PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [smul_eq_mul]
  by_cases hrx : r x = 0
  · simp [hrx]
  · have hm_meas : m.toMeasure {x} ≠ 0 := by
      rw [m.toMeasure_apply_singleton x (measurableSet_singleton x)]
      exact hsub ((r.mem_support_iff x).2 hrx)
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ x hm_meas (measure_ne_top _ _),
      measureReal_def, measureReal_def,
      r.toMeasure_apply_singleton x (measurableSet_singleton x),
      m.toMeasure_apply_singleton x (measurableSet_singleton x)]

private lemma klDiv_pmf_mix_ne_top [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {r m : PMF X} (hsub : r.support ⊆ m.support) : klDiv r.toMeasure m.toMeasure ≠ ∞ :=
  klDiv_ne_top ((pmf_ac_iff_support_subset r m).2 hsub) Integrable.of_finite

private lemma mix_apply_toReal {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF X) (x : X) :
    (p.mix hab q x).toReal = (a : ℝ) * (p x).toReal + (b : ℝ) * (q x).toReal := by
  rw [PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- **Jensen–Shannon mixture defect identity**: for probability mass functions $p, q$ on a finite
measurable singleton space $X$ and strictly positive weights $a, b > 0$ with $a + b = 1$,
$H_{\mathbb{R}}(a p + b q) - (a H_{\mathbb{R}}(p) + b H_{\mathbb{R}}(q)) =
a (D(P_p \Vert P_{a p + b q}))_{\mathbb{R}} + b (D(P_q \Vert P_{a p + b q}))_{\mathbb{R}}$. -/
theorem pmfShannonEntropyReal_mix_sub_eq [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (p q : PMF X) :
    pmfShannonEntropyReal (p.mix hab q) -
        ((a : ℝ) * pmfShannonEntropyReal p + (b : ℝ) * pmfShannonEntropyReal q) =
      (a : ℝ) * (klDiv p.toMeasure (p.mix hab q).toMeasure).toReal +
        (b : ℝ) * (klDiv q.toMeasure (p.mix hab q).toMeasure).toReal := by
  rw [toReal_klDiv_pmf_eq_sum (by simp [PMF.support_mix ha hb hab]),
    toReal_klDiv_pmf_eq_sum (by simp [PMF.support_mix ha hb hab])]
  simp only [pmfShannonEntropyReal_def, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mix_apply_toReal hab p q x]
  set u : ℝ := (p x).toReal; set v : ℝ := (q x).toReal
  set w : ℝ := (a : ℝ) * u + (b : ℝ) * v
  have hu_nn : 0 ≤ u := ENNReal.toReal_nonneg; have hv_nn : 0 ≤ v := ENNReal.toReal_nonneg
  have ha_pos : 0 < (a : ℝ) := ha; have hb_pos : 0 < (b : ℝ) := hb
  rcases eq_or_lt_of_le (by positivity : 0 ≤ w) with hw0 | hw_pos
  · have hu0 : u = 0 := by nlinarith
    have hv0 : v = 0 := by nlinarith
    simp [← hw0, hu0, hv0]
  · have hlog_term : ∀ (c z : ℝ), c * (z * Real.log (z / w)) =
        -c * Real.negMulLog z - c * z * Real.log w := fun c z ↦ by
      rcases eq_or_ne z 0 with rfl | hz <;>
        [simp; (rw [Real.negMulLog, Real.log_div hz hw_pos.ne']; ring)]
    rw [hlog_term (a : ℝ) u, hlog_term (b : ℝ) v, Real.negMulLog]; dsimp only [w]; ring

/-- **Midpoint Jensen–Shannon concavity gap identity**: at equal weights $a = b = \tfrac{1}{2}$,
the Shannon-entropy concavity gap equals `(jensenShannonDiv p.toMeasure q.toMeasure).toReal`. -/
theorem pmfShannonEntropyReal_midpoint_sub_eq_jensenShannonDiv [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    pmfShannonEntropyReal (p.mix (show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by ext; norm_num) q) -
        ((2⁻¹ : ℝ) * pmfShannonEntropyReal p + (2⁻¹ : ℝ) * pmfShannonEntropyReal q) =
      (jensenShannonDiv p.toMeasure q.toMeasure).toReal := by
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  have hpos : (0 : ℝ≥0) < 2⁻¹ := by norm_num
  have hkp : klDiv p.toMeasure (p.mix hhalf q).toMeasure ≠ ∞ :=
    klDiv_pmf_mix_ne_top (by simp [PMF.support_mix hpos hpos hhalf])
  have hkq : klDiv q.toMeasure (p.mix hhalf q).toMeasure ≠ ∞ :=
    klDiv_pmf_mix_ne_top (by simp [PMF.support_mix hpos hpos hhalf])
  have hgap := pmfShannonEntropyReal_mix_sub_eq hpos hpos hhalf p q
  rw [NNReal.coe_inv, NNReal.coe_ofNat] at hgap
  rw [hgap, jensenShannonDiv_def, ← PMF.toMeasure_mix hhalf p q,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hkp)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hkq), ENNReal.toReal_mul, ENNReal.toReal_mul]; norm_num

/-- **Concavity of Shannon entropy on probability mass functions**: for any $p, q : \mathrm{PMF}\,X$
on a finite type $X$ and weights $a, b \ge 0$ with $a + b = 1$,
$a H_{\mathbb{R}}(p) + b H_{\mathbb{R}}(q) \le H_{\mathbb{R}}(a p + b q)$. -/
theorem add_mul_pmfShannonEntropyReal_le_mix [Fintype X] {a b : ℝ≥0} (hab : a + b = 1)
    (p q : PMF X) :
    (a : ℝ) * pmfShannonEntropyReal p + (b : ℝ) * pmfShannonEntropyReal q ≤
      pmfShannonEntropyReal (p.mix hab q) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · have hb1 : b = 1 := by simpa using hab
    subst hb1; rw [show p.mix hab q = q by ext x; simp]; simp
  rcases eq_or_ne b 0 with rfl | hb0
  · have ha1 : a = 1 := by simpa using hab
    subst ha1; rw [show p.mix hab q = p by ext x; simp]; simp
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hgap := pmfShannonEntropyReal_mix_sub_eq (pos_iff_ne_zero.2 ha0) (pos_iff_ne_zero.2 hb0)
    hab p q
  have hnn : 0 ≤ (a : ℝ) * (klDiv p.toMeasure (p.mix hab q).toMeasure).toReal +
      (b : ℝ) * (klDiv q.toMeasure (p.mix hab q).toMeasure).toReal := by positivity
  linarith

/-- **Binary-entropy upper bound on the entropy of a two-component mixture**: for any
$p, q : \mathrm{PMF}\,X$ on a finite type $X$ and weights $a, b \ge 0$ with $a + b = 1$,
$H_{\mathbb{R}}(a p + b q) \le a H_{\mathbb{R}}(p) + b H_{\mathbb{R}}(q) + h_{\mathrm{bin}}(a)$. -/
theorem pmfShannonEntropyReal_mix_le_add_binEntropy [Fintype X] {a b : ℝ≥0} (hab : a + b = 1)
    (p q : PMF X) :
    pmfShannonEntropyReal (p.mix hab q) ≤
      (a : ℝ) * pmfShannonEntropyReal p + (b : ℝ) * pmfShannonEntropyReal q +
        Real.binEntropy (a : ℝ) := by
  have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  rcases eq_or_ne a 0 with rfl | ha0
  · have hb1 : b = 1 := by simpa using hab
    subst hb1; rw [show p.mix hab q = q by ext x; simp]; simp
  rcases eq_or_ne b 0 with rfl | hb0
  · have ha1 : a = 1 := by simpa using hab
    subst ha1; rw [show p.mix hab q = p by ext x; simp]; simp
  have ha : 0 < a := pos_iff_ne_zero.2 ha0; have hb : 0 < b := pos_iff_ne_zero.2 hb0
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hgap := pmfShannonEntropyReal_mix_sub_eq ha hb hab p q
  rw [toReal_klDiv_pmf_eq_sum (by simp [PMF.support_mix ha hb hab]),
    toReal_klDiv_pmf_eq_sum (by simp [PMF.support_mix ha hb hab])] at hgap
  set m := p.mix hab q
  have ha_pos : 0 < (a : ℝ) := ha; have hb_pos : 0 < (b : ℝ) := hb
  have hlog_le : ∀ (r : PMF X) {c : ℝ} (hc : 0 < c),
      (∀ x : X, c * (r x).toReal ≤ (m x).toReal) →
        ∑ x : X, (r x).toReal * Real.log ((r x).toReal / (m x).toReal) ≤ -Real.log c :=
    fun r {c} hc hcm ↦ by
      calc ∑ x : X, (r x).toReal * Real.log ((r x).toReal / (m x).toReal)
          ≤ ∑ x : X, (r x).toReal * (-Real.log c) := Finset.sum_le_sum fun x _ ↦ by
            rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := r x)) with hr0 | hr_pos
            · simp [← hr0]
            · have hm_pos : 0 < (m x).toReal := lt_of_lt_of_le (mul_pos hc hr_pos) (hcm x)
              have hdiv : (r x).toReal / (m x).toReal ≤ c⁻¹ := by
                rw [div_le_iff₀ hm_pos, ← div_eq_inv_mul, le_div_iff₀' hc]; exact hcm x
              refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
              rw [← Real.log_inv]; exact Real.log_le_log (div_pos hr_pos hm_pos) hdiv
        _ = -Real.log c := by rw [← Finset.sum_mul, r.sum_toReal_eq_one, one_mul]
  have hp_bound := hlog_le p ha_pos fun x ↦ by
    rw [mix_apply_toReal hab p q x]
    linarith [mul_nonneg hb_pos.le (ENNReal.toReal_nonneg (a := q x))]
  have hq_bound := hlog_le q hb_pos fun x ↦ by
    rw [mix_apply_toReal hab p q x]
    linarith [mul_nonneg ha_pos.le (ENNReal.toReal_nonneg (a := p x))]
  have hbin : (a : ℝ) * (-Real.log (a : ℝ)) + (b : ℝ) * (-Real.log (b : ℝ)) =
      Real.binEntropy (a : ℝ) := by
    rw [show (b : ℝ) = 1 - (a : ℝ) by linarith, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.negMulLog, Real.negMulLog]; ring
  linarith [mul_le_mul_of_nonneg_left hp_bound ha_pos.le,
    mul_le_mul_of_nonneg_left hq_bound hb_pos.le]

/-- **Strict concavity equality characterization**: for strictly positive weights $a, b > 0$ with
$a + b = 1$ on a finite type $X$, $a H_{\mathbb{R}}(p) + b H_{\mathbb{R}}(q) =
H_{\mathbb{R}}(a p + b q)$ if and only if $p = q$. -/
theorem add_mul_pmfShannonEntropyReal_eq_mix_iff [Fintype X] {a b : ℝ≥0} (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) (p q : PMF X) :
    (a : ℝ) * pmfShannonEntropyReal p + (b : ℝ) * pmfShannonEntropyReal q =
        pmfShannonEntropyReal (p.mix hab q) ↔ p = q := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by
    subst h
    have hmix : p.mix hab p = p := by
      ext x; rw [PMF.mix_apply, ← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
    have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    rw [hmix, ← add_mul, hab_r, one_mul]⟩
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hkp_fin : klDiv p.toMeasure (p.mix hab q).toMeasure ≠ ∞ :=
    klDiv_pmf_mix_ne_top (by simp [PMF.support_mix ha hb hab])
  have hkq_fin : klDiv q.toMeasure (p.mix hab q).toMeasure ≠ ∞ :=
    klDiv_pmf_mix_ne_top (by simp [PMF.support_mix ha hb hab])
  set m := p.mix hab q
  have hgap := pmfShannonEntropyReal_mix_sub_eq ha hb hab p q
  have ha_pos : 0 < (a : ℝ) := ha; have hb_pos : 0 < (b : ℝ) := hb
  have hp_tr0 : (klDiv p.toMeasure m.toMeasure).toReal = 0 := by
    nlinarith [ENNReal.toReal_nonneg (a := klDiv p.toMeasure m.toMeasure),
      ENNReal.toReal_nonneg (a := klDiv q.toMeasure m.toMeasure)]
  have hq_tr0 : (klDiv q.toMeasure m.toMeasure).toReal = 0 := by
    nlinarith [ENNReal.toReal_nonneg (a := klDiv p.toMeasure m.toMeasure),
      ENNReal.toReal_nonneg (a := klDiv q.toMeasure m.toMeasure)]
  have hpm : p = m := PMF.toMeasure_inj.1 <| klDiv_eq_zero_iff.1 <|
    ((ENNReal.toReal_eq_zero_iff _).1 hp_tr0).resolve_right hkp_fin
  have hqm : q = m := PMF.toMeasure_inj.1 <| klDiv_eq_zero_iff.1 <|
    ((ENNReal.toReal_eq_zero_iff _).1 hq_tr0).resolve_right hkq_fin
  exact hpm.trans hqm.symm

/-- **Shannon's grouping (coarse-graining) axiom**: for every $p : \mathrm{PMF}\,X$ and every map
$f : X \to Y$ between finite types, $H_{\mathbb{R}}(p) = H_{\mathbb{R}}(f_\# p) +
\sum_{y : (f_\# p)(y) \ne 0} (f_\# p)(y)\, H_{\mathbb{R}}(p_{X \mid f = y})$. -/
theorem pmfShannonEntropyReal_grouping [Fintype X] [Fintype Y] (p : PMF X) (f : X → Y) :
    pmfShannonEntropyReal p =
      pmfShannonEntropyReal (p.map f) +
        ∑ y : Y, if hy : p.map f y ≠ 0 then
          (p.map f y).toReal * pmfShannonEntropyReal (p.fiberCond f y hy)
        else 0 := by
  classical
  have hfiber_sum : ∀ y : Y, ∑ x with f x = y, p x = p.map f y := fun y ↦ by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases hfx : f x = y <;> [simp [hfx]; simp [hfx, Ne.symm hfx]]
  rw [pmfShannonEntropyReal_def,
    ← Finset.sum_fiberwise_of_maps_to (g := f) (fun x _ ↦ Finset.mem_univ (f x)),
    pmfShannonEntropyReal_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : p.map f y = 0
  · have hpx0 : ∀ x : X, f x = y → p x = 0 := fun x hfx ↦ by
      have hle : p x ≤ ∑ a with f a = y, p a :=
        Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_filter.2 ⟨Finset.mem_univ x, hfx⟩)
      exact le_antisymm (hle.trans_eq ((hfiber_sum y).trans hy)) zero_le
    have hlhs : ∑ x with f x = y, Real.negMulLog (p x).toReal = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [hpx0 x (Finset.mem_filter.1 hx).2]
    rw [hlhs, dif_neg (not_not.2 hy), hy]; simp
  · rw [dif_pos hy]
    set c : PMF X := p.fiberCond f y hy
    have hpx_eq : ∀ x : X, f x = y → (p x).toReal = (p.map f y).toReal * (c x).toReal :=
      fun x hfx ↦ by
        have hc : c x = p x * (p.map f y)⁻¹ := by
          simp [c, Set.mem_preimage, Set.mem_singleton_iff, hfx]
        have hp_mul : p x = p.map f y * c x := by
          rw [hc, mul_comm (p x), ← mul_assoc,
            ENNReal.mul_inv_cancel hy ((p.map f).apply_ne_top y), one_mul]
        rw [hp_mul, ENNReal.toReal_mul]
    have hcx_zero : ∀ x : X, f x ≠ y → (c x).toReal = 0 := fun x hfx ↦ by
      have hc : c x = 0 := by simp [c, Set.mem_preimage, Set.mem_singleton_iff, hfx]
      simp [hc]
    have hc_sum : ∑ x with f x = y, (c x).toReal = 1 := by
      rw [← c.sum_toReal_eq_one, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by
        split_ifs with hfx <;> [rfl; exact (hcx_zero x hfx).symm]
    have hcond_sum : pmfShannonEntropyReal c = ∑ x with f x = y, Real.negMulLog (c x).toReal := by
      rw [pmfShannonEntropyReal_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by split_ifs with hfx <;> [rfl; simp [hcx_zero x hfx]]
    have hlhs : ∑ x with f x = y, Real.negMulLog (p x).toReal =
        ∑ x with f x = y, ((c x).toReal * Real.negMulLog (p.map f y).toReal +
          (p.map f y).toReal * Real.negMulLog (c x).toReal) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [hpx_eq x (Finset.mem_filter.1 hx).2, Real.negMulLog_mul]
    rw [hlhs, Finset.sum_add_distrib, ← Finset.sum_mul, hc_sum, one_mul,
      ← Finset.mul_sum, ← hcond_sum]

/-- **Deterministic pushforward contraction**: for any $p : \mathrm{PMF}\,X$ and any function
$f : X \to Y$ between finite types, $H_{\mathbb{R}}(f_\# p) \le H_{\mathbb{R}}(p)$. -/
theorem pmfShannonEntropyReal_map_le [Fintype X] [Fintype Y] (p : PMF X) (f : X → Y) :
    pmfShannonEntropyReal (p.map f) ≤ pmfShannonEntropyReal p := by
  rw [pmfShannonEntropyReal_grouping p f]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun y _ ↦ ?_)
  split_ifs with hy <;> [exact mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _);
    exact le_rfl]

/-- **Support-injectivity characterization of pushforward entropy preservation**: for finite types
$X, Y$, $H_{\mathbb{R}}(f_\# p) = H_{\mathbb{R}}(p)$ if and only if $f$ is injective on
$\mathrm{supp}(p)$. -/
theorem pmfShannonEntropyReal_map_eq_iff [Fintype X] [Fintype Y] (p : PMF X) (f : X → Y) :
    pmfShannonEntropyReal (p.map f) = pmfShannonEntropyReal p ↔ Set.InjOn f p.support := by
  have hterm_nn : ∀ y : Y,
      0 ≤ (if hy : p.map f y ≠ 0 then
        (p.map f y).toReal * pmfShannonEntropyReal (p.fiberCond f y hy) else 0) := fun y ↦ by
    split_ifs with hy <;> [exact mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _);
      exact le_rfl]
  rw [pmfShannonEntropyReal_grouping p f,
    show pmfShannonEntropyReal (p.map f) =
        pmfShannonEntropyReal (p.map f) +
          (∑ y : Y, if hy : p.map f y ≠ 0 then
            (p.map f y).toReal * pmfShannonEntropyReal (p.fiberCond f y hy) else 0) ↔
        (∑ y : Y, if hy : p.map f y ≠ 0 then
          (p.map f y).toReal * pmfShannonEntropyReal (p.fiberCond f y hy) else 0) = 0 from
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_nn y]
  refine ⟨fun h x₁ hx₁ x₂ hx₂ hfx ↦ ?_, fun hinj y _ ↦ ?_⟩
  · have hy : p.map f (f x₁) ≠ 0 :=
      ((p.map f).mem_support_iff (f x₁)).1 ((PMF.mem_support_map_iff f p (f x₁)).2 ⟨x₁, hx₁, rfl⟩)
    have h0 := h (f x₁) (Finset.mem_univ _)
    rw [dif_pos hy, mul_eq_zero] at h0
    have hq_pos : (p.map f (f x₁)).toReal ≠ 0 :=
      (ENNReal.toReal_pos hy ((p.map f).apply_ne_top _)).ne'
    obtain ⟨a, ha⟩ := (pmfShannonEntropyReal_eq_zero_iff _).1 (h0.resolve_left hq_pos)
    have hsupp := congrArg PMF.support ha
    rw [PMF.support_fiberCond, PMF.support_pure] at hsupp
    have hmem₁ : x₁ ∈ ({a} : Set X) := by rw [← hsupp]; exact ⟨rfl, hx₁⟩
    have hmem₂ : x₂ ∈ ({a} : Set X) := by rw [← hsupp]; exact ⟨hfx.symm, hx₂⟩
    exact (Set.mem_singleton_iff.1 hmem₁).trans (Set.mem_singleton_iff.1 hmem₂).symm
  · split_ifs with hy
    · obtain ⟨x₀, hx₀, hfx₀⟩ :=
        (PMF.mem_support_map_iff f p y).1 (((p.map f).mem_support_iff y).2 hy)
      have hpure : p.fiberCond f y hy = PMF.pure x₀ := by
        have hsupp : (p.fiberCond f y hy).support = {x₀} := by
          ext x
          rw [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_singleton_iff]
          exact ⟨fun ⟨hfx, hx⟩ ↦ hinj hx hx₀ (hfx.trans hfx₀.symm), fun h ↦ h ▸ ⟨hfx₀, hx₀⟩⟩
        have h1 : p.fiberCond f y hy x₀ = 1 := ((p.fiberCond f y hy).apply_eq_one_iff x₀).2 hsupp
        ext x
        by_cases hxx₀ : x = x₀
        · subst hxx₀; simp [h1]
        · have hx_not : x ∉ (p.fiberCond f y hy).support := by simp [hsupp, hxx₀]
          simp [((p.fiberCond f y hy).apply_eq_zero_iff x).2 hx_not, PMF.pure_apply, hxx₀]
      rw [hpure, pmfShannonEntropyReal_pure, mul_zero]
    · rfl

/-- If $f : X \to Y$ is injective on $X$, then $H_{\mathbb{R}}(f_\# p) = H_{\mathbb{R}}(p)$. -/
theorem pmfShannonEntropyReal_map_of_injective [Fintype X] [Fintype Y] (p : PMF X) {f : X → Y}
    (hf : Function.Injective f) :
    pmfShannonEntropyReal (p.map f) = pmfShannonEntropyReal p :=
  (pmfShannonEntropyReal_map_eq_iff p f).2 hf.injOn

/-- Measure pushforward contraction: $H_{\mathbb{R}}(f_\# \mu) \le H_{\mathbb{R}}(\mu)$. -/
theorem shannonEntropyReal_map_le [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → Y} (hf : Measurable f) :
    shannonEntropyReal (μ.map f) ≤ shannonEntropyReal μ := by
  have hmap : μ.map f = (μ.toPMF.map f).toMeasure := by
    conv_lhs => rw [← μ.toPMF_toMeasure]
    exact PMF.toMeasure_map f μ.toPMF hf
  rw [hmap, shannonEntropyReal_toMeasure]
  conv_rhs => rw [← μ.toPMF_toMeasure, shannonEntropyReal_toMeasure]
  exact pmfShannonEntropyReal_map_le μ.toPMF f

/-- **Random-variable post-processing contraction**: for a.e.-measurable $U : \Omega \to X$ and
measurable $f : X \to Y$, $H_{P,\mathbb{R}}(f \circ U) \le H_{P,\mathbb{R}}(U)$. -/
theorem shannonEntropyRVReal_comp_le {Ω : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X}
    (hU : AEMeasurable U P) {f : X → Y} (hf : Measurable f) :
    shannonEntropyRVReal (f ∘ U) P ≤ shannonEntropyRVReal U P := by
  rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
    ← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hU]
  have := Measure.isProbabilityMeasure_map hU
  exact shannonEntropyReal_map_le (P.map U) hf

end ConcavityAndGrouping

section Witnesses

/-- On `Bool`, distinct Dirac probability mass functions satisfy strict midpoint concavity
$0 = \tfrac{1}{2} H_{\mathbb{R}}(p) + \tfrac{1}{2} H_{\mathbb{R}}(q) <
H_{\mathbb{R}}(\tfrac{1}{2} p + \tfrac{1}{2} q) = \log 2$. -/
theorem exists_pmf_bool_strict_concavity :
    ∃ (p q : PMF Bool), p ≠ q ∧
      (2⁻¹ : ℝ) * pmfShannonEntropyReal p + (2⁻¹ : ℝ) * pmfShannonEntropyReal q <
        pmfShannonEntropyReal (p.mix (show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by ext; norm_num) q) := by
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  refine ⟨PMF.pure false, PMF.pure true, fun h ↦ ?_, ?_⟩
  · have := congrArg (fun r : PMF Bool ↦ r false) h; simp [PMF.pure_apply] at this
  · refine lt_of_le_of_ne
      (add_mul_pmfShannonEntropyReal_le_mix hhalf (PMF.pure false) (PMF.pure true)) fun heq ↦ ?_
    have hpq := (add_mul_pmfShannonEntropyReal_eq_mix_iff (by norm_num) (by norm_num) hhalf
      (PMF.pure false) (PMF.pure true)).1 heq
    have := congrArg (fun r : PMF Bool ↦ r false) hpq; simp [PMF.pure_apply] at this

/-- On `Fin 3`, pushing the uniform distribution forward along a map that merges two states strictly
decreases real-valued Shannon entropy: $H_{\mathbb{R}}(f_\# p) < H_{\mathbb{R}}(p)$. -/
theorem exists_pmf_fin_three_strict_map_lt :
    ∃ (p : PMF (Fin 3)) (f : Fin 3 → Bool),
      ¬ Set.InjOn f p.support ∧ 0 < pmfShannonEntropyReal (p.map f) ∧
        pmfShannonEntropyReal (p.map f) < pmfShannonEntropyReal p := by
  let p : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
  let f : Fin 3 → Bool := fun i ↦ decide (i = 0)
  have hnot_inj : ¬ Set.InjOn f p.support := fun hinj ↦
    (by decide : (1 : Fin 3) ≠ 2) (hinj (by simp [p]) (by simp [p]) (by decide))
  have hlt : pmfShannonEntropyReal (p.map f) < pmfShannonEntropyReal p :=
    lt_of_le_of_ne (pmfShannonEntropyReal_map_le p f)
      ((pmfShannonEntropyReal_map_eq_iff p f).not.2 hnot_inj)
  have hpos : 0 < pmfShannonEntropyReal (p.map f) := by
    refine lt_of_le_of_ne (pmfShannonEntropyReal_nonneg _) fun h0 ↦ ?_
    obtain ⟨b, hb⟩ := (pmfShannonEntropyReal_eq_zero_iff (p.map f)).1 h0.symm
    have hsupp := congrArg PMF.support hb
    rw [PMF.support_map, PMF.support_pure] at hsupp
    have ht : true ∈ ({b} : Set Bool) := by rw [← hsupp]; exact ⟨0, by simp [p], by decide⟩
    have hf : false ∈ ({b} : Set Bool) := by rw [← hsupp]; exact ⟨1, by simp [p], by decide⟩
    exact Bool.false_ne_true ((Set.mem_singleton_iff.1 hf).trans (Set.mem_singleton_iff.1 ht).symm)
  exact ⟨p, f, hnot_inj, hpos, hlt⟩

/-- On `Bool`, the uniform probability mass function attains the maximum entropy $\log 2 > 0$. -/
theorem exists_pmf_bool_log_card_attained :
    ∃ p : PMF Bool, 0 < pmfShannonEntropyReal p ∧
      pmfShannonEntropyReal p = Real.log (Fintype.card Bool) := by
  refine ⟨PMF.uniformFintype Bool, ?_, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl⟩
  rw [(pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, Fintype.card_bool]
  exact Real.log_pos (by norm_num)

end Witnesses

section DiscreteKLDiv

variable {X : Type*}

/-- Discrete Kullback–Leibler divergence $D(p \Vert q) = \sum_{x : p(x) \ne 0} p(x) \log(p(x)/q(x))$
between real-valued weight functions on a finite type `X`. -/
def discreteKLDiv [Fintype X] (p q : X → ℝ) : ℝ :=
  by classical exact ∑ x with p x ≠ 0, p x * Real.log (p x / q x)

/-- Conditional-sum unfolding of `discreteKLDiv`. -/
lemma discreteKLDiv_def [Fintype X] (p q : X → ℝ) :
    discreteKLDiv p q = ∑ x, if p x = 0 then 0 else p x * Real.log (p x / q x) := by
  classical simp only [discreteKLDiv, Finset.sum_filter, ite_not]

/-- Unfiltered sum identity `discreteKLDiv p q = ∑ x, p x * log (p x / q x)`. -/
lemma discreteKLDiv_eq_sum [Fintype X] (p q : X → ℝ) :
    discreteKLDiv p q = ∑ x, p x * Real.log (p x / q x) := by
  rw [discreteKLDiv_def]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs with hx <;> simp [hx]

/-- `discreteKLDiv p p = 0`. -/
@[simp, grind =] lemma discreteKLDiv_self [Fintype X] (p : X → ℝ) :
    discreteKLDiv p p = 0 := by
  rw [discreteKLDiv_def]
  exact Finset.sum_eq_zero fun x _ ↦ by split_ifs with hx <;> [rfl; simp [div_self hx]]

private lemma discreteKL_summand_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : v = 0 → u = 0) : 0 ≤ u * Real.log (u / v) - (u - v) := by
  by_cases hu0 : u = 0
  · simp [hu0, hv]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm (mt huv hu0))
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    rw [show Real.log (v / u) = -Real.log (u / v) by rw [← inv_div, Real.log_inv]] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    have hsimp : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
    linarith

/-- Gibbs' inequality for discrete KL divergence when `∑ q ≤ ∑ p` and `supp(p) ⊆ supp(q)`. -/
theorem discreteKLDiv_nonneg_of_sum_le [Fintype X] {p q : X → ℝ}
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    (hsum : ∑ x, q x ≤ ∑ x, p x) (hsupp : ∀ x, q x = 0 → p x = 0) :
    0 ≤ discreteKLDiv p q := by
  have hsum_nn : 0 ≤ ∑ x, (p x * Real.log (p x / q x) - (p x - q x)) :=
    Finset.sum_nonneg fun x _ ↦ discreteKL_summand_nonneg (hp₀ x) (hq₀ x) (hsupp x)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum] at hsum_nn
  linarith

/-- Gibbs' inequality on the probability simplex: `0 ≤ discreteKLDiv p q`. -/
theorem discreteKLDiv_nonneg [Fintype X] {p q : X → ℝ}
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1) (hsupp : ∀ x, q x = 0 → p x = 0) :
    0 ≤ discreteKLDiv p q :=
  discreteKLDiv_nonneg_of_sum_le hp₀ hq₀ (hq₁.trans_le hp₁.symm.le) hsupp

end DiscreteKLDiv
end InformationTheory

end

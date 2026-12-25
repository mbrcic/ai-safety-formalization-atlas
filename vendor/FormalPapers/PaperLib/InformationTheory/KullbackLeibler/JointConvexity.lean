module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.RadonNikodym
public import PaperLib.Compat.TotalVariation

import PaperLib.Compat.KullbackLeibler
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Convexity, Symmetrizations, and Mixture Geometry of Relative Entropy

This module develops perspective convexity of the relative-entropy generator `klFun`, the finite
log-sum inequality with its proportionality equality criterion, joint convexity and Markov-kernel
mixture contraction of the mass-corrected Kullback–Leibler divergence `klDiv` on arbitrary
measurable spaces, and the structural, integral, and metric comparison theory of the Jeffreys and
Jensen–Shannon symmetrizations:

1. **Perspective convexity and finite log-sum inequality**: perspective convexity of `klFun` on
   $[0, \infty)$ with equality iff $x_1 y_2 = x_2 y_1$, and the finite log-sum inequality.
2. **Joint convexity and kernel mixture contraction**: joint convexity, reference convexity,
   finite-mixture convexity, and Markov-kernel composition bounds for `klDiv`.
3. **Jeffreys divergence**: `InformationTheory.jeffreysDiv` ($D(\mu \Vert \nu) + D(\nu \Vert \mu)$),
   symmetry, Gibbs characterization, scaling, data processing, joint convexity, product
   tensorization, finiteness, mass-cancellation integral formula, and Pinsker bounds.
4. **Jensen–Shannon divergence**: `InformationTheory.jensenShannonDiv`, symmetry, Gibbs
   characterization, scaling, data processing, joint convexity, Lin's sharp total-variation bound
   $D_{\mathrm{JS}}(\mu, \nu) \le \frac{\log 2}{2} \|\mu - \nu\|_{\mathrm{TV}}$, universal
   finiteness, $\log 2$ probability bound, Pinsker lower bound, and Dirac $\log 2$ attainment.

## Main declarations

- `InformationTheory.mul_klFun_div_add_le`, `InformationTheory.mul_klFun_div_add_eq_iff`,
  `InformationTheory.mul_klFun_div_add_lt_of_ne`, `InformationTheory.sum_mul_log_div_le`,
  `InformationTheory.sum_mul_log_div_eq_iff`.
- `InformationTheory.klDiv_smul_add_smul_le_add`, `InformationTheory.klDiv_smul_add_smul_right_le`,
  `InformationTheory.klDiv_finset_sum_le`, `InformationTheory.klDiv_comp_le_klDiv_add_lintegral`,
  `InformationTheory.klDiv_comp_same_le_lintegral`.
- `InformationTheory.jeffreysDiv`, `InformationTheory.jeffreysDiv_def`,
  `InformationTheory.jeffreysDiv_self`, `InformationTheory.jeffreysDiv_eq_zero_iff`,
  `InformationTheory.jeffreysDiv_comm`, `InformationTheory.jeffreysDiv_smul_same`,
  `InformationTheory.jeffreysDiv_map_le`, `InformationTheory.jeffreysDiv_comp_right_le`,
  `InformationTheory.jeffreysDiv_smul_add_smul_le_add`,
  `InformationTheory.jeffreysDiv_finset_sum_le`, `InformationTheory.jeffreysDiv_prod_prod`,
  `InformationTheory.jeffreysDiv_ne_top_iff`, `InformationTheory.jeffreysDiv_ne_top`,
  `InformationTheory.toReal_jeffreysDiv_of_ac`, `InformationTheory.etvDist_sq_le_mul_jeffreysDiv`,
  `InformationTheory.etvDist_sq_le_jeffreysDiv`.
- `InformationTheory.jensenShannonDiv`, `InformationTheory.jensenShannonDiv_def`,
  `InformationTheory.jensenShannonDiv_self`, `InformationTheory.jensenShannonDiv_eq_zero_iff`,
  `InformationTheory.jensenShannonDiv_comm`, `InformationTheory.jensenShannonDiv_smul_same`,
  `InformationTheory.jensenShannonDiv_map_le`, `InformationTheory.jensenShannonDiv_comp_right_le`,
  `InformationTheory.jensenShannonDiv_smul_add_smul_le_add`,
  `InformationTheory.jensenShannonDiv_finset_sum_le`,
  `InformationTheory.jensenShannonDiv_le_mul_etvDist`,
  `InformationTheory.jensenShannonDiv_le_ofReal_mul_add_measureReal`,
  `InformationTheory.jensenShannonDiv_ne_top`, `InformationTheory.jensenShannonDiv_lt_top`,
  `InformationTheory.jensenShannonDiv_le_ofReal_log_two`,
  `InformationTheory.etvDist_sq_le_eight_mul_jensenShannonDiv`.
- `InformationTheory.klDiv_dirac_midpoint_of_ne`, `InformationTheory.jensenShannonDiv_dirac_of_ne`,
  `InformationTheory.jensenShannonDiv_dirac_pos_of_ne`, `InformationTheory.jeffreysDiv_dirac_of_ne`,
  `InformationTheory.exists_jensenShannonDiv_eq_ofReal_log_two`,
  `InformationTheory.exists_jeffreysDiv_pos_lt_top`,
  `InformationTheory.jensenShannonDiv_dirac_bool_false_true`,
  `InformationTheory.jensenShannonDiv_dirac_real_zero_one`.

## References

* Kilian Fatras, Thibault Séjourné, Nicolas Courty, Rémi Flamary, *Unbalanced minibatch Optimal
  Transport; applications to Domain Adaptation*, arXiv:2103.03606 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Perspective convexity of `klFun` and the finite log-sum inequality -/

section PerspectiveAndLogSum

private lemma klFun_perspective_comb {x₁ x₂ y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    (x₁ + x₂) / (y₁ + y₂) =
      y₁ / (y₁ + y₂) * (x₁ / y₁) + y₂ / (y₁ + y₂) * (x₂ / y₂) := by
  have := (add_pos hy₁ hy₂).ne'; have := hy₁.ne'; have := hy₂.ne'
  field_simp

/-- **Two-point perspective convexity of `klFun`**: for $x_1, x_2 \ge 0$ and $y_1, y_2 > 0$,
$(y_1 + y_2)\,\phi_{\mathrm{KL}}((x_1 + x_2)/(y_1 + y_2)) \le
y_1\,\phi_{\mathrm{KL}}(x_1/y_1) + y_2\,\phi_{\mathrm{KL}}(x_2/y_2)$. -/
theorem mul_klFun_div_add_le {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    (y₁ + y₂) * klFun ((x₁ + x₂) / (y₁ + y₂)) ≤
      y₁ * klFun (x₁ / y₁) + y₂ * klFun (x₂ / y₂) := by
  have hy : 0 < y₁ + y₂ := add_pos hy₁ hy₂
  have hcvx := convexOn_klFun.2 (div_nonneg hx₁ hy₁.le) (div_nonneg hx₂ hy₂.le)
    (div_nonneg hy₁.le hy.le) (div_nonneg hy₂.le hy.le) (by rw [← add_div, div_self hy.ne'])
  simp only [smul_eq_mul, ← klFun_perspective_comb hy₁ hy₂] at hcvx
  have := hy.ne'
  exact (mul_le_mul_of_nonneg_left hcvx hy.le).trans_eq (by field_simp)

/-- **Strict two-point perspective convexity of `klFun`**: for $x_1, x_2 \ge 0$ and
$y_1, y_2 > 0$ with $x_1 y_2 \ne x_2 y_1$, the perspective inequality is strict. -/
theorem mul_klFun_div_add_lt_of_ne {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hne : x₁ * y₂ ≠ x₂ * y₁) :
    (y₁ + y₂) * klFun ((x₁ + x₂) / (y₁ + y₂)) <
      y₁ * klFun (x₁ / y₁) + y₂ * klFun (x₂ / y₂) := by
  have hy : 0 < y₁ + y₂ := add_pos hy₁ hy₂
  have hscvx := strictConvexOn_klFun.2 (div_nonneg hx₁ hy₁.le) (div_nonneg hx₂ hy₂.le)
    (by rwa [ne_eq, div_eq_div_iff hy₁.ne' hy₂.ne']) (div_pos hy₁ hy) (div_pos hy₂ hy)
    (by rw [← add_div, div_self hy.ne'])
  simp only [smul_eq_mul, ← klFun_perspective_comb hy₁ hy₂] at hscvx
  have := hy.ne'
  exact (mul_lt_mul_of_pos_left hscvx hy).trans_eq (by field_simp)

/-- **Equality in perspective convexity of `klFun`**: for $x_1, x_2 \ge 0$ and $y_1, y_2 > 0$,
$(y_1 + y_2)\,\phi_{\mathrm{KL}}((x_1 + x_2)/(y_1 + y_2)) =
y_1\,\phi_{\mathrm{KL}}(x_1/y_1) + y_2\,\phi_{\mathrm{KL}}(x_2/y_2)$ holds if and only if
$x_1 y_2 = x_2 y_1$. -/
theorem mul_klFun_div_add_eq_iff {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    (y₁ + y₂) * klFun ((x₁ + x₂) / (y₁ + y₂)) =
      y₁ * klFun (x₁ / y₁) + y₂ * klFun (x₂ / y₂) ↔ x₁ * y₂ = x₂ * y₁ := by
  refine ⟨fun heq ↦ ?_, fun hprop ↦ ?_⟩
  · by_contra hne
    exact (mul_klFun_div_add_lt_of_ne hx₁ hx₂ hy₁ hy₂ hne).ne heq
  · have hdiv₂ : (x₁ + x₂) / (y₁ + y₂) = x₁ / y₁ :=
      (div_eq_div_iff (add_pos hy₁ hy₂).ne' hy₁.ne').2 (by linarith)
    rw [(div_eq_div_iff hy₂.ne' hy₁.ne').2 hprop.symm, hdiv₂, add_mul]

private lemma mul_log_div_term_eq_klFun {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hr : 0 < r) :
    a * Real.log (a / b) - a * Real.log r + b * r - a = b * r * klFun ((a / b) / r) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [klFun_zero]
  · have := hb.ne'; have hr' := hr.ne'
    rw [klFun_apply, Real.log_div (div_pos ha_pos hb).ne' hr']
    have hcancel : b * r * (a / b / r) = a := by field_simp
    linear_combination -hcancel * (Real.log (a / b) - Real.log r) + hcancel

private lemma sum_mul_log_div_sub_eq_sum_klFun {ι : Type*} {s : Finset ι} {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i)
    (hA : 0 < ∑ i ∈ s, a i) (hB : 0 < ∑ i ∈ s, b i) :
    (∑ i ∈ s, a i * Real.log (a i / b i)) -
        (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) =
      ∑ i ∈ s, b i * ((∑ j ∈ s, a j) / ∑ j ∈ s, b j) *
        klFun ((a i / b i) / ((∑ j ∈ s, a j) / ∑ j ∈ s, b j)) := by
  set A := ∑ j ∈ s, a j; set B := ∑ j ∈ s, b j; set r := A / B
  rw [Finset.sum_congr rfl fun i hi ↦
    (mul_log_div_term_eq_klFun (ha i hi) (hb i hi) (div_pos hA hB)).symm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  linarith [mul_div_cancel₀ A hB.ne']

/-- **Finite log-sum inequality**: for a nonempty finite set $s$, nonnegative reals $a_i \ge 0$,
and strictly positive reals $b_i > 0$,
$(\sum_{i \in s} a_i) \log\bigl((\sum_{i \in s} a_i) / \sum_{i \in s} b_i\bigr) \le
\sum_{i \in s} a_i \log(a_i / b_i)$. -/
theorem sum_mul_log_div_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  have hB : 0 < ∑ i ∈ s, b i := Finset.sum_pos hb hs
  rcases (Finset.sum_nonneg ha).eq_or_lt with hA0 | hA_pos
  · have ha0 := (Finset.sum_eq_zero_iff_of_nonneg ha).1 hA0.symm
    rw [← hA0, zero_mul, Finset.sum_eq_zero fun i hi ↦ by simp [ha0 i hi]]
  · suffices 0 ≤ (∑ i ∈ s, a i * Real.log (a i / b i)) -
        (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) by linarith
    rw [sum_mul_log_div_sub_eq_sum_klFun ha hb hA_pos hB]
    refine Finset.sum_nonneg fun i hi ↦ mul_nonneg (mul_pos (hb i hi) (div_pos hA_pos hB)).le ?_
    exact klFun_nonneg (div_nonneg (div_nonneg (ha i hi) (hb i hi).le) (div_pos hA_pos hB).le)

/-- **Equality in the finite log-sum inequality**: for a nonempty finite set $s$, $a_i \ge 0$,
and $b_i > 0$, equality holds in the log-sum inequality if and only if
$a_i \sum_{j \in s} b_j = b_i \sum_{j \in s} a_j$ for every $i \in s$. -/
theorem sum_mul_log_div_eq_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) =
        (∑ i ∈ s, a i * Real.log (a i / b i)) ↔
      ∀ i ∈ s, a i * (∑ j ∈ s, b j) = b i * ∑ j ∈ s, a j := by
  have hB : 0 < ∑ j ∈ s, b j := Finset.sum_pos hb hs
  rcases (Finset.sum_nonneg ha).eq_or_lt with hA0 | hA_pos
  · have ha0 := (Finset.sum_eq_zero_iff_of_nonneg ha).1 hA0.symm
    refine ⟨fun _ i hi ↦ by simp [ha0 i hi, ← hA0], fun _ ↦ ?_⟩
    rw [← hA0, zero_mul, Finset.sum_eq_zero fun i hi ↦ by simp [ha0 i hi]]
  · set A := ∑ j ∈ s, a j; set B := ∑ j ∈ s, b j; set r := A / B
    have hr : 0 < r := div_pos hA_pos hB
    calc A * Real.log r = ∑ i ∈ s, a i * Real.log (a i / b i)
        ↔ (∑ i ∈ s, a i * Real.log (a i / b i)) - A * Real.log r = 0 := by
          constructor <;> intro h <;> linarith
      _ ↔ ∑ i ∈ s, b i * r * klFun ((a i / b i) / r) = 0 := by
          rw [sum_mul_log_div_sub_eq_sum_klFun ha hb hA_pos hB]
      _ ↔ ∀ i ∈ s, b i * r * klFun ((a i / b i) / r) = 0 :=
          Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ mul_nonneg (mul_pos (hb i hi) hr).le
            (klFun_nonneg (div_nonneg (div_nonneg (ha i hi) (hb i hi).le) hr.le))
      _ ↔ ∀ i ∈ s, a i * B = b i * A := forall₂_congr fun i hi ↦ by
          rw [mul_eq_zero, or_iff_right (mul_pos (hb i hi) hr).ne',
            klFun_eq_zero_iff (div_nonneg (div_nonneg (ha i hi) (hb i hi).le) hr.le),
            div_eq_one_iff_eq hr.ne', div_eq_div_iff (hb i hi).ne' hB.ne', mul_comm A (b i)]

end PerspectiveAndLogSum

/-! ### Joint convexity and kernel mixture contraction of relative entropy -/

section JointConvexity

variable {α β ι : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

private lemma klFun_mix_le_weighted {a b r₁ r₂ v₁ v₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv : a * v₁ + b * v₂ = 1) :
    klFun (a * (r₁ * v₁) + b * (r₂ * v₂)) ≤ a * v₁ * klFun r₁ + b * v₂ * klFun r₂ := by
  rcases hv₁.eq_or_lt with rfl | hv₁_pos
  · have hbv₂ : b * v₂ = 1 := by linarith
    simp [hbv₂, show b * (r₂ * v₂) = r₂ by linear_combination r₂ * hbv₂]
  rcases hv₂.eq_or_lt with rfl | hv₂_pos
  · have hav₁ : a * v₁ = 1 := by linarith
    simp [hav₁, show a * (r₁ * v₁) = r₁ by linear_combination r₁ * hav₁]
  · have hy₁ : 0 < a * v₁ := mul_pos ha hv₁_pos
    have hy₂ : 0 < b * v₂ := mul_pos hb hv₂_pos
    have hpersp := mul_klFun_div_add_le (mul_nonneg hy₁.le hr₁) (mul_nonneg hy₂.le hr₂) hy₁ hy₂
    rw [hv, one_mul, div_one, mul_div_cancel_left₀ r₁ hy₁.ne',
      mul_div_cancel_left₀ r₂ hy₂.ne'] at hpersp
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hpersp

private lemma ac_left_of_nnreal_smul_add {ν₁ ν₂ : Measure α} {a b : ℝ≥0} (ha : a ≠ 0) :
    ν₁ ≪ a • ν₁ + b • ν₂ :=
  (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.2 ha)).trans
    (Measure.absolutelyContinuous_of_le fun s ↦ by
      rw [Measure.add_apply, Measure.coe_nnreal_smul]; exact le_self_add)

private lemma ac_right_of_nnreal_smul_add {ν₁ ν₂ : Measure α} {a b : ℝ≥0} (hb : b ≠ 0) :
    ν₂ ≪ a • ν₁ + b • ν₂ :=
  add_comm (a • ν₁) (b • ν₂) ▸ ac_left_of_nnreal_smul_add hb

private lemma isProbabilityMeasure_smul_add {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : ℝ≥0} (hab : a + b = 1) :
    IsProbabilityMeasure (a • μ + b • ν) :=
  ⟨by simp [Measure.add_apply, Measure.smul_apply, ← ENNReal.coe_add, hab]⟩

private lemma rnDeriv_smul_add_toReal_ae (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    (a b : ℝ≥0) :
    let ρ := a • μ + b • ν
    ∀ᵐ x ∂ρ, (a : ℝ) * (μ.rnDeriv ρ x).toReal + b * (ν.rnDeriv ρ x).toReal = 1 := by
  intro ρ
  filter_upwards [Measure.rnDeriv_add' (a • μ) (b • ν) ρ,
    Measure.rnDeriv_smul_left' μ ρ a, Measure.rnDeriv_smul_left' ν ρ b, ρ.rnDeriv_self,
    Measure.rnDeriv_lt_top μ ρ, Measure.rnDeriv_lt_top ν ρ] with x hadd hμ hν hself hμlt hνlt
  simp only [Pi.add_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hadd hμ hν
  simp only [Measure.coe_nnreal_smul] at hadd hμ hν
  have h1 : (a : ℝ≥0∞) * μ.rnDeriv ρ x + (b : ℝ≥0∞) * ν.rnDeriv ρ x = 1 := by
    rw [← hμ, ← hν, ← hadd]; simpa [ρ, Measure.coe_nnreal_smul] using hself
  have h1' := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hμlt.ne)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hνlt.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ENNReal.toReal_one] at h1'

/-- **Joint convexity of relative entropy**: for arbitrary finite measures $\mu_1, \mu_2, \nu_1,
\nu_2$ on a measurable space and weights $a, b \in \mathbb{R}_{\ge 0}$ with $a + b = 1$,
$D(a \mu_1 + b \mu_2 \Vert a \nu_1 + b \nu_2) \le a D(\mu_1 \Vert \nu_1) + b D(\mu_2 \Vert \nu_2)$.
No topological or equal-mass assumptions are required. -/
theorem klDiv_smul_add_smul_le_add {μ₁ μ₂ ν₁ ν₂ : Measure α}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {a b : ℝ≥0} (hab : a + b = 1) :
    klDiv (a • μ₁ + b • μ₂) (a • ν₁ + b • ν₂) ≤ a * klDiv μ₁ ν₁ + b * klDiv μ₂ ν₂ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [show b = 1 by simpa using hab]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [show a = 1 by simpa using hab]
  by_cases h₁ : klDiv μ₁ ν₁ = ∞
  · simp [h₁, ha]
  by_cases h₂ : klDiv μ₂ ν₂ = ∞
  · simp [h₂, hb]
  have hμν₁ : μ₁ ≪ ν₁ := (klDiv_ne_top_iff.1 h₁).1
  have hμν₂ : μ₂ ≪ ν₂ := (klDiv_ne_top_iff.1 h₂).1
  set ρ : Measure α := a • ν₁ + b • ν₂
  have hν₁ρ : ν₁ ≪ ρ := ac_left_of_nnreal_smul_add ha
  have hν₂ρ : ν₂ ≪ ρ := ac_right_of_nnreal_smul_add hb
  have hμρ : a • μ₁ + b • μ₂ ≪ ρ :=
    ((hμν₁.trans hν₁ρ).smul_left a).add_left ((hμν₂.trans hν₂ρ).smul_left b)
  have ha_pos : 0 < (a : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
  have hb_pos : 0 < (b : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hb)
  have h_ae : ∀ᵐ x ∂ρ,
      ENNReal.ofReal (klFun (((a • μ₁ + b • μ₂).rnDeriv ρ x).toReal)) ≤
        (a : ℝ≥0∞) * (ν₁.rnDeriv ρ x * ENNReal.ofReal (klFun ((μ₁.rnDeriv ν₁ x).toReal))) +
          (b : ℝ≥0∞) * (ν₂.rnDeriv ρ x * ENNReal.ofReal (klFun ((μ₂.rnDeriv ν₂ x).toReal))) := by
    filter_upwards [Measure.rnDeriv_add' (a • μ₁) (b • μ₂) ρ,
      Measure.rnDeriv_smul_left' μ₁ ρ a, Measure.rnDeriv_smul_left' μ₂ ρ b,
      Measure.rnDeriv_mul_rnDeriv (κ := ρ) hμν₁, Measure.rnDeriv_mul_rnDeriv (κ := ρ) hμν₂,
      rnDeriv_smul_add_toReal_ae ν₁ ν₂ a b, Measure.rnDeriv_lt_top ν₁ ρ,
      Measure.rnDeriv_lt_top ν₂ ρ, Measure.rnDeriv_lt_top μ₁ ρ, Measure.rnDeriv_lt_top μ₂ ρ] with
      x hμ_add hμ₁_smul hμ₂_smul hchain₁ hchain₂ hv_sum hv₁_lt hv₂_lt hu₁_lt hu₂_lt
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, ENNReal.smul_def, smul_eq_mul]
      at hμ_add hμ₁_smul hμ₂_smul hchain₁ hchain₂
    simp only [Measure.coe_nnreal_smul] at hμ_add hμ₁_smul hμ₂_smul
    have hmix_toReal : ((a • μ₁ + b • μ₂).rnDeriv ρ x).toReal =
        a * ((μ₁.rnDeriv ν₁ x).toReal * (ν₁.rnDeriv ρ x).toReal) +
          b * ((μ₂.rnDeriv ν₂ x).toReal * (ν₂.rnDeriv ρ x).toReal) := by
      rw [hμ_add, hμ₁_smul, hμ₂_smul,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hu₁_lt.ne)
          (ENNReal.mul_ne_top ENNReal.coe_ne_top hu₂_lt.ne),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
        ← hchain₁, ← hchain₂, ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hpt := klFun_mix_le_weighted (r₁ := (μ₁.rnDeriv ν₁ x).toReal)
      (r₂ := (μ₂.rnDeriv ν₂ x).toReal) ha_pos hb_pos ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg hv_sum
    have hk₁ : 0 ≤ klFun (μ₁.rnDeriv ν₁ x).toReal := klFun_nonneg ENNReal.toReal_nonneg
    have hk₂ : 0 ≤ klFun (μ₂.rnDeriv ν₂ x).toReal := klFun_nonneg ENNReal.toReal_nonneg
    refine (hmix_toReal ▸ ENNReal.ofReal_le_ofReal hpt).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc (a : ℝ), mul_assoc (b : ℝ),
      ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_toReal hv₁_lt.ne, ENNReal.ofReal_toReal hv₂_lt.ne]
  rw [klDiv_eq_lintegral_klFun_of_ac hμρ, klDiv_eq_lintegral_klFun_of_ac hμν₁,
    klDiv_eq_lintegral_klFun_of_ac hμν₂]
  refine (lintegral_mono_ae h_ae).trans_eq ?_
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_rnDeriv_mul hν₁ρ (by fun_prop),
    lintegral_rnDeriv_mul hν₂ρ (by fun_prop)]

/-- **Convexity of relative entropy in its reference measure**: for any finite measures
$\mu, \nu_1, \nu_2$ and weights $a, b \in \mathbb{R}_{\ge 0}$ with $a + b = 1$,
$D(\mu \Vert a \nu_1 + b \nu_2) \le a D(\mu \Vert \nu_1) + b D(\mu \Vert \nu_2)$. -/
theorem klDiv_smul_add_smul_right_le {μ ν₁ ν₂ : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {a b : ℝ≥0} (hab : a + b = 1) :
    klDiv μ (a • ν₁ + b • ν₂) ≤ a * klDiv μ ν₁ + b * klDiv μ ν₂ := by
  simpa only [← add_smul, hab, one_smul] using klDiv_smul_add_smul_le_add (μ₁ := μ) (μ₂ := μ) hab

/-- **Finite-mixture joint convexity of relative entropy**: for a finite set $s$, weights
$w_i \in \mathbb{R}_{\ge 0}$ summing to $1$, and families of finite measures $(\mu_i)_{i \in s}$
and $(\nu_i)_{i \in s}$,
$D(\sum_{i \in s} w_i \mu_i \Vert \sum_{i \in s} w_i \nu_i) \le
\sum_{i \in s} w_i D(\mu_i \Vert \nu_i)$. -/
theorem klDiv_finset_sum_le {s : Finset ι} {w : ι → ℝ≥0} (hw : ∑ i ∈ s, w i = 1)
    {μ ν : ι → Measure α} [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] :
    klDiv (∑ i ∈ s, w i • μ i) (∑ i ∈ s, w i • ν i) ≤ ∑ i ∈ s, w i * klDiv (μ i) (ν i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hw
  | insert i₀ J hi₀ ih =>
    rw [Finset.sum_insert hi₀] at hw ⊢
    rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀]
    set t : ℝ≥0 := ∑ j ∈ J, w j
    rcases eq_or_ne t 0 with ht0 | ht_ne
    · have hwJ : ∀ j ∈ J, w j = 0 := Finset.sum_eq_zero_iff.1 ht0
      rw [show w i₀ = 1 by simpa [t, ht0] using hw, one_smul, one_smul, ENNReal.coe_one, one_mul,
        Finset.sum_eq_zero fun j hj ↦ by simp [hwJ j hj],
        Finset.sum_eq_zero fun j hj ↦ by simp [hwJ j hj],
        Finset.sum_eq_zero fun j hj ↦ by simp [hwJ j hj], add_zero, add_zero, add_zero]
    · let w' : ι → ℝ≥0 := fun j ↦ w j / t
      have hw' : ∑ j ∈ J, w' j = 1 := by dsimp [w']; rw [← Finset.sum_div, div_self ht_ne]
      have hsmul_eq (f : ι → Measure α) : ∑ j ∈ J, w j • f j = t • ∑ j ∈ J, w' j • f j := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_cancel₀ _ ht_ne]
      rw [hsmul_eq μ, hsmul_eq ν]
      refine (klDiv_smul_add_smul_le_add hw).trans
        ((add_le_add_right (mul_le_mul_right (ih hw') _) _).trans_eq ?_)
      congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← mul_assoc, ← ENNReal.coe_mul, mul_div_cancel₀ _ ht_ne]

/-- **Markov-kernel mixture contraction of relative entropy**: when $\alpha$ is countable or
$\Sigma_\beta$ is countably generated, for finite measures $\mu, \nu$ on $\alpha$ and Markov
kernels $\kappa, \eta : \alpha \leadsto \beta$,
$D(\kappa \circ_m \mu \Vert \eta \circ_m \nu) \le
D(\mu \Vert \nu) + \int_\alpha^- D(\kappa(x) \Vert \eta(x))\,d\mu(x)$. -/
theorem klDiv_comp_le_klDiv_add_lintegral [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (κ ∘ₘ μ) (η ∘ₘ ν) ≤ klDiv μ ν + ∫⁻ x, klDiv (κ x) (η x) ∂μ :=
  calc klDiv (κ ∘ₘ μ) (η ∘ₘ ν)
      = klDiv (μ ⊗ₘ κ).snd (ν ⊗ₘ η).snd := by rw [Measure.snd_compProd, Measure.snd_compProd]
    _ ≤ klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) := klDiv_map_le _ _ measurable_snd
    _ = klDiv μ ν + ∫⁻ x, klDiv (κ x) (η x) ∂μ := TauCeti.klDiv_compProd_eq_add_lintegral

/-- **Same-input Markov-kernel convexity bound**: when $\alpha$ is countable or $\Sigma_\beta$ is
countably generated, for any finite measure $\mu$ on $\alpha$ and Markov kernels
$\kappa, \eta : \alpha \leadsto \beta$,
$D(\kappa \circ_m \mu \Vert \eta \circ_m \mu) \le
\int_\alpha^- D(\kappa(x) \Vert \eta(x))\,d\mu(x)$. -/
theorem klDiv_comp_same_le_lintegral [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ : Measure α} [IsFiniteMeasure μ] {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (κ ∘ₘ μ) (η ∘ₘ μ) ≤ ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  simpa using klDiv_comp_le_klDiv_add_lintegral (μ := μ) (ν := μ) (κ := κ) (η := η)

end JointConvexity

/-! ### Jeffreys symmetrized divergence -/

section JeffreysDiv

variable {α β ι : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- The **Jeffreys divergence** (symmetrized Kullback–Leibler divergence) between two measures
$\mu$ and $\nu$, given by $D_{\mathrm{J}}(\mu, \nu) = D(\mu \Vert \nu) + D(\nu \Vert \mu)$ in
$[0, \infty]$. -/
noncomputable def jeffreysDiv (μ ν : Measure α) : ℝ≥0∞ :=
  klDiv μ ν + klDiv ν μ

/-- Definitional unfolding of `jeffreysDiv` as `klDiv μ ν + klDiv ν μ`. -/
theorem jeffreysDiv_def (μ ν : Measure α) :
    jeffreysDiv μ ν = klDiv μ ν + klDiv ν μ := by
  rfl

/-- Symmetry of Jeffreys divergence: $D_{\mathrm{J}}(\mu, \nu) = D_{\mathrm{J}}(\nu, \mu)$. -/
theorem jeffreysDiv_comm (μ ν : Measure α) :
    jeffreysDiv μ ν = jeffreysDiv ν μ := by
  rw [jeffreysDiv_def, jeffreysDiv_def, add_comm]

/-- The Jeffreys divergence from any `σ`-finite measure to itself is zero. -/
@[simp, grind =]
theorem jeffreysDiv_self (μ : Measure α) [SigmaFinite μ] :
    jeffreysDiv μ μ = 0 := by
  simp [jeffreysDiv_def]

/-- The Jeffreys divergence between a nonzero measure and the zero measure is `∞`. -/
@[simp, grind =]
theorem jeffreysDiv_zero_right {μ : Measure α} [NeZero μ] :
    jeffreysDiv μ 0 = ∞ := by
  simp [jeffreysDiv_def]

/-- The Jeffreys divergence between the zero measure and a nonzero measure is `∞`. -/
@[simp, grind =]
theorem jeffreysDiv_zero_left {ν : Measure α} [NeZero ν] :
    jeffreysDiv 0 ν = ∞ := by
  simp [jeffreysDiv_def]

/-- For finite measures `μ` and `ν`, `jeffreysDiv μ ν = 0` if and only if `μ = ν`. -/
@[simp, grind =]
theorem jeffreysDiv_eq_zero_iff {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    jeffreysDiv μ ν = 0 ↔ μ = ν := by
  rw [jeffreysDiv_def, add_eq_zero, klDiv_eq_zero_iff, klDiv_eq_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩

/-- Scaling homogeneity of Jeffreys divergence for finite measures:
$D_{\mathrm{J}}(c \mu, c \nu) = c D_{\mathrm{J}}(\mu, \nu)$ for $c \in \mathbb{R}_{\ge 0}$. -/
theorem jeffreysDiv_smul_same {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (c : ℝ≥0) :
    jeffreysDiv (c • μ) (c • ν) = c * jeffreysDiv μ ν := by
  rw [jeffreysDiv_def, jeffreysDiv_def, klDiv_smul_same, klDiv_smul_same, mul_add]

/-- **Data-processing inequality for Jeffreys divergence** along measurable maps:
$D_{\mathrm{J}}(g_\# \mu, g_\# \nu) \le D_{\mathrm{J}}(\mu, \nu)$. -/
theorem jeffreysDiv_map_le {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : α → β} (hg : Measurable g) :
    jeffreysDiv (μ.map g) (ν.map g) ≤ jeffreysDiv μ ν :=
  add_le_add (klDiv_map_le μ ν hg) (klDiv_map_le ν μ hg)

/-- **Data-processing inequality for Jeffreys divergence** along a Markov kernel:
$D_{\mathrm{J}}(\kappa \circ_m \mu, \kappa \circ_m \nu) \le D_{\mathrm{J}}(\mu, \nu)$. -/
theorem jeffreysDiv_comp_right_le {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {κ : Kernel α β} [IsMarkovKernel κ] :
    jeffreysDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ jeffreysDiv μ ν :=
  add_le_add (klDiv_comp_right_le μ ν κ) (klDiv_comp_right_le ν μ κ)

/-- **Joint convexity of Jeffreys divergence**: for finite measures $\mu_1, \mu_2, \nu_1, \nu_2$
and weights $a, b \in \mathbb{R}_{\ge 0}$ with $a + b = 1$,
$D_{\mathrm{J}}(a \mu_1 + b \mu_2, a \nu_1 + b \nu_2) \le
a D_{\mathrm{J}}(\mu_1, \nu_1) + b D_{\mathrm{J}}(\mu_2, \nu_2)$. -/
theorem jeffreysDiv_smul_add_smul_le_add {μ₁ μ₂ ν₁ ν₂ : Measure α}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {a b : ℝ≥0} (hab : a + b = 1) :
    jeffreysDiv (a • μ₁ + b • μ₂) (a • ν₁ + b • ν₂) ≤
      a * jeffreysDiv μ₁ ν₁ + b * jeffreysDiv μ₂ ν₂ :=
  (add_le_add (klDiv_smul_add_smul_le_add hab) (klDiv_smul_add_smul_le_add hab)).trans_eq
    (by simp only [jeffreysDiv_def]; ring)

/-- **Finite-mixture joint convexity of Jeffreys divergence**. -/
theorem jeffreysDiv_finset_sum_le {s : Finset ι} {w : ι → ℝ≥0} (hw : ∑ i ∈ s, w i = 1)
    {μ ν : ι → Measure α} [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] :
    jeffreysDiv (∑ i ∈ s, w i • μ i) (∑ i ∈ s, w i • ν i) ≤
      ∑ i ∈ s, w i * jeffreysDiv (μ i) (ν i) := by
  simp_rw [jeffreysDiv_def, mul_add, Finset.sum_add_distrib]
  exact add_le_add (klDiv_finset_sum_le hw) (klDiv_finset_sum_le hw)

/-- **Product tensorization of Jeffreys divergence** for probability measures:
$D_{\mathrm{J}}(\mu_1 \otimes \mu_2, \nu_1 \otimes \nu_2) =
D_{\mathrm{J}}(\mu_1, \nu_1) + D_{\mathrm{J}}(\mu_2, \nu_2)$. -/
theorem jeffreysDiv_prod_prod {μ₁ ν₁ : Measure α} {μ₂ ν₂ : Measure β}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    jeffreysDiv (μ₁.prod μ₂) (ν₁.prod ν₂) = jeffreysDiv μ₁ ν₁ + jeffreysDiv μ₂ ν₂ := by
  rw [jeffreysDiv_def, TauCeti.klDiv_prod_prod, TauCeti.klDiv_prod_prod,
    jeffreysDiv_def, jeffreysDiv_def]
  ac_rfl

/-- Characterization of finiteness of Jeffreys divergence: $D_{\mathrm{J}}(\mu, \nu) < \infty$
if and only if $\mu \ll \nu$, $\nu \ll \mu$, $\mathrm{llr}(\mu, \nu) \in L^1(\mu)$, and
$\mathrm{llr}(\nu, \mu) \in L^1(\nu)$. -/
theorem jeffreysDiv_ne_top_iff {μ ν : Measure α} :
    jeffreysDiv μ ν ≠ ∞ ↔
      μ ≪ ν ∧ ν ≪ μ ∧ Integrable (llr μ ν) μ ∧ Integrable (llr ν μ) ν := by
  rw [jeffreysDiv_def, ENNReal.add_ne_top, klDiv_ne_top_iff, klDiv_ne_top_iff]
  tauto

/-- Sufficient condition for finiteness of Jeffreys divergence. -/
theorem jeffreysDiv_ne_top {μ ν : Measure α} (hμν : μ ≪ ν) (hνμ : ν ≪ μ)
    (h₁ : Integrable (llr μ ν) μ) (h₂ : Integrable (llr ν μ) ν) :
    jeffreysDiv μ ν ≠ ∞ :=
  jeffreysDiv_ne_top_iff.2 ⟨hμν, hνμ, h₁, h₂⟩

/-- **Integral formula for Jeffreys divergence of mutually absolutely continuous finite measures**:
if $\mu \ll \nu$, $\nu \ll \mu$, $\mathrm{llr}(\mu, \nu) \in L^1(\mu)$, and
$\mathrm{llr}(\nu, \mu) \in L^1(\nu)$, then the mass-correction terms cancel and
$D_{\mathrm{J}}(\mu, \nu) = \int \bigl(\frac{d\mu}{d\nu}(x) - 1\bigr)
\log\frac{d\mu}{d\nu}(x)\,d\nu(x)$, without assuming $\mu(\mathcal{X}) = \nu(\mathcal{X})$. -/
theorem toReal_jeffreysDiv_of_ac {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ)
    (h₁ : Integrable (llr μ ν) μ) (h₂ : Integrable (llr ν μ) ν) :
    (jeffreysDiv μ ν).toReal =
      ∫ x, ((μ.rnDeriv ν x).toReal - 1) * Real.log (μ.rnDeriv ν x).toReal ∂ν := by
  rw [jeffreysDiv_def, ENNReal.toReal_add (klDiv_ne_top hμν h₁) (klDiv_ne_top hνμ h₂),
    toReal_klDiv hμν h₁, toReal_klDiv hνμ h₂,
    show (∫ a, llr μ ν a ∂μ + ν.real univ - μ.real univ) +
      (∫ a, llr ν μ a ∂ν + μ.real univ - ν.real univ) =
      ∫ a, llr μ ν a ∂μ + ∫ a, llr ν μ a ∂ν by ring,
    ← integral_rnDeriv_mul_log hμν]
  have h_neg : llr ν μ =ᵐ[ν] fun x ↦ -Real.log (μ.rnDeriv ν x).toReal :=
    (neg_llr hνμ).mono fun x hx ↦ by
      rw [Pi.neg_apply, neg_eq_iff_eq_neg] at hx; rw [hx, llr_def]
  rw [integral_congr_ae h_neg,
    ← integral_add ((integrable_rnDeriv_mul_log_iff hμν).2 h₁) ((integrable_congr h_neg).1 h₂)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- **Pinsker's inequality for Jeffreys divergence of equal-mass finite measures**: if
$\mu(\mathcal{X}) = \nu(\mathcal{X})$, then
$\|\mu - \nu\|_{\mathrm{TV}}^2 \le \mu(\mathcal{X}) \, D_{\mathrm{J}}(\mu, \nu)$. -/
theorem etvDist_sq_le_mul_jeffreysDiv {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ) :
    etvDist μ ν ^ 2 ≤ μ Set.univ * jeffreysDiv μ ν := by
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  have h₂ : etvDist μ ν ^ 2 ≤ 2 * μ Set.univ * klDiv ν μ := by
    rw [etvDist_comm, hmass]; exact TauCeti.etvDist_sq_le_two_mul_mass_mul_klDiv hmass.symm
  calc 2 * etvDist μ ν ^ 2
      ≤ 2 * μ Set.univ * klDiv μ ν + 2 * μ Set.univ * klDiv ν μ := by
        rw [two_mul]; exact add_le_add (TauCeti.etvDist_sq_le_two_mul_mass_mul_klDiv hmass) h₂
    _ = 2 * (μ Set.univ * jeffreysDiv μ ν) := by rw [jeffreysDiv_def]; ring

/-- **Pinsker's inequality for Jeffreys divergence of probability measures**:
$\|\mu - \nu\|_{\mathrm{TV}}^2 \le D_{\mathrm{J}}(\mu, \nu)$. -/
theorem etvDist_sq_le_jeffreysDiv {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : etvDist μ ν ^ 2 ≤ jeffreysDiv μ ν := by
  simpa using etvDist_sq_le_mul_jeffreysDiv (μ := μ) (ν := ν) (by simp)

end JeffreysDiv

/-! ### Jensen–Shannon divergence -/

section JensenShannonDiv

variable {α β ι : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- The **Jensen–Shannon divergence** between two measures $\mu$ and $\nu$, defined against their
midpoint mixture $m = \frac{1}{2}\mu + \frac{1}{2}\nu$ by
$D_{\mathrm{JS}}(\mu, \nu) = \frac{1}{2} D(\mu \Vert m) + \frac{1}{2} D(\nu \Vert m) \in
[0, \infty]$. -/
noncomputable def jensenShannonDiv (μ ν : Measure α) : ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0) * klDiv μ ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν) +
    (2⁻¹ : ℝ≥0) * klDiv ν ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν)

/-- Definitional unfolding of `jensenShannonDiv` in terms of `klDiv` against the midpoint mixture
`(2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν`. -/
theorem jensenShannonDiv_def (μ ν : Measure α) :
    jensenShannonDiv μ ν =
      (2⁻¹ : ℝ≥0) * klDiv μ ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν) +
        (2⁻¹ : ℝ≥0) * klDiv ν ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν) := by
  rfl

/-- Symmetry of Jensen–Shannon divergence:
$D_{\mathrm{JS}}(\mu, \nu) = D_{\mathrm{JS}}(\nu, \mu)$. -/
theorem jensenShannonDiv_comm (μ ν : Measure α) :
    jensenShannonDiv μ ν = jensenShannonDiv ν μ := by
  rw [jensenShannonDiv_def, jensenShannonDiv_def,
    add_comm ((2⁻¹ : ℝ≥0) • ν) ((2⁻¹ : ℝ≥0) • μ), add_comm]

private lemma half_add_half_nnreal : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num

private lemma half_smul_add_half_smul_self (μ : Measure α) :
    (2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • μ = μ := by
  rw [← add_smul, half_add_half_nnreal, one_smul]

/-- The Jensen–Shannon divergence from any `σ`-finite measure to itself is zero. -/
@[simp, grind =]
theorem jensenShannonDiv_self (μ : Measure α) [SigmaFinite μ] :
    jensenShannonDiv μ μ = 0 := by
  rw [jensenShannonDiv_def, half_smul_add_half_smul_self, klDiv_self, mul_zero, add_zero]

/-- For finite measures `μ` and `ν`, `jensenShannonDiv μ ν = 0` if and only if `μ = ν`. -/
@[simp, grind =]
theorem jensenShannonDiv_eq_zero_iff {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    jensenShannonDiv μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ jensenShannonDiv_self μ⟩
  have h2 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
  rw [jensenShannonDiv_def, add_eq_zero, mul_eq_zero, mul_eq_zero,
    or_iff_right h2, or_iff_right h2, klDiv_eq_zero_iff, klDiv_eq_zero_iff] at h
  exact h.1.trans h.2.symm

/-- Scaling homogeneity of Jensen–Shannon divergence for finite measures:
$D_{\mathrm{JS}}(c \mu, c \nu) = c D_{\mathrm{JS}}(\mu, \nu)$ for $c \in \mathbb{R}_{\ge 0}$. -/
theorem jensenShannonDiv_smul_same {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (c : ℝ≥0) :
    jensenShannonDiv (c • μ) (c • ν) = c * jensenShannonDiv μ ν := by
  have hmid : (2⁻¹ : ℝ≥0) • (c • μ) + (2⁻¹ : ℝ≥0) • (c • ν) =
      c • ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν) := by
    rw [smul_add, smul_comm (2⁻¹ : ℝ≥0) c, smul_comm (2⁻¹ : ℝ≥0) c]
  rw [jensenShannonDiv_def, jensenShannonDiv_def, hmid, klDiv_smul_same, klDiv_smul_same]
  ring

/-- **Data-processing inequality for Jensen–Shannon divergence** along measurable maps:
$D_{\mathrm{JS}}(g_\# \mu, g_\# \nu) \le D_{\mathrm{JS}}(\mu, \nu)$. -/
theorem jensenShannonDiv_map_le {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : α → β} (hg : Measurable g) :
    jensenShannonDiv (μ.map g) (ν.map g) ≤ jensenShannonDiv μ ν := by
  have hmid : (2⁻¹ : ℝ≥0) • μ.map g + (2⁻¹ : ℝ≥0) • ν.map g =
      ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν).map g := by
    rw [Measure.map_add _ _ hg, Measure.map_smul,
      Measure.map_smul]
  rw [jensenShannonDiv_def, jensenShannonDiv_def, hmid]
  gcongr <;> exact klDiv_map_le _ _ hg

/-- **Data-processing inequality for Jensen–Shannon divergence** along a Markov kernel:
$D_{\mathrm{JS}}(\kappa \circ_m \mu, \kappa \circ_m \nu) \le D_{\mathrm{JS}}(\mu, \nu)$. -/
theorem jensenShannonDiv_comp_right_le {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {κ : Kernel α β} [IsMarkovKernel κ] :
    jensenShannonDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ jensenShannonDiv μ ν := by
  have hmid : (2⁻¹ : ℝ≥0) • (κ ∘ₘ μ) + (2⁻¹ : ℝ≥0) • (κ ∘ₘ ν) =
      κ ∘ₘ ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν) := by
    rw [Measure.comp_add, ← Measure.coe_nnreal_smul (2⁻¹ : ℝ≥0) μ,
      ← Measure.coe_nnreal_smul (2⁻¹ : ℝ≥0) ν, Measure.comp_smul, Measure.comp_smul,
      Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]
  rw [jensenShannonDiv_def, jensenShannonDiv_def, hmid]
  gcongr <;> exact klDiv_comp_right_le _ _ κ

/-- **Joint convexity of Jensen–Shannon divergence**: for finite measures
$\mu_1, \mu_2, \nu_1, \nu_2$ and weights $a, b \in \mathbb{R}_{\ge 0}$ with $a + b = 1$,
$D_{\mathrm{JS}}(a \mu_1 + b \mu_2, a \nu_1 + b \nu_2) \le
a D_{\mathrm{JS}}(\mu_1, \nu_1) + b D_{\mathrm{JS}}(\mu_2, \nu_2)$. -/
theorem jensenShannonDiv_smul_add_smul_le_add {μ₁ μ₂ ν₁ ν₂ : Measure α}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {a b : ℝ≥0} (hab : a + b = 1) :
    jensenShannonDiv (a • μ₁ + b • μ₂) (a • ν₁ + b • ν₂) ≤
      a * jensenShannonDiv μ₁ ν₁ + b * jensenShannonDiv μ₂ ν₂ := by
  set m₁ := (2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • ν₁
  set m₂ := (2⁻¹ : ℝ≥0) • μ₂ + (2⁻¹ : ℝ≥0) • ν₂
  have hmid : (2⁻¹ : ℝ≥0) • (a • μ₁ + b • μ₂) + (2⁻¹ : ℝ≥0) • (a • ν₁ + b • ν₂) =
      a • m₁ + b • m₂ := by
    simp only [m₁, m₂, smul_add, smul_comm (2⁻¹ : ℝ≥0) a, smul_comm (2⁻¹ : ℝ≥0) b]; ac_rfl
  rw [jensenShannonDiv_def, jensenShannonDiv_def, jensenShannonDiv_def, hmid]
  refine (add_le_add (mul_le_mul_right (klDiv_smul_add_smul_le_add hab) _)
    (mul_le_mul_right (klDiv_smul_add_smul_le_add hab) _)).trans_eq (by ring)

/-- **Finite-mixture joint convexity of Jensen–Shannon divergence**. -/
theorem jensenShannonDiv_finset_sum_le {s : Finset ι} {w : ι → ℝ≥0} (hw : ∑ i ∈ s, w i = 1)
    {μ ν : ι → Measure α} [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] :
    jensenShannonDiv (∑ i ∈ s, w i • μ i) (∑ i ∈ s, w i • ν i) ≤
      ∑ i ∈ s, w i * jensenShannonDiv (μ i) (ν i) := by
  let m : ι → Measure α := fun i ↦ (2⁻¹ : ℝ≥0) • μ i + (2⁻¹ : ℝ≥0) • ν i
  have hmid : (2⁻¹ : ℝ≥0) • (∑ i ∈ s, w i • μ i) + (2⁻¹ : ℝ≥0) • (∑ i ∈ s, w i • ν i) =
      ∑ i ∈ s, w i • m i := by
    simp only [m, Finset.smul_sum, ← Finset.sum_add_distrib, smul_add]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_comm (2⁻¹ : ℝ≥0) (w i), smul_comm (2⁻¹ : ℝ≥0) (w i)]
  rw [jensenShannonDiv_def, hmid]
  refine (add_le_add (mul_le_mul_right (klDiv_finset_sum_le hw) _)
    (mul_le_mul_right (klDiv_finset_sum_le hw) _)).trans_eq ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, jensenShannonDiv_def, m]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma half_klFun_add_half_klFun_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v = 2) :
    2⁻¹ * klFun u + 2⁻¹ * klFun v ≤ Real.log 2 / 2 * |u - v| := by
  wlog hvu : v ≤ u generalizing u v
  · rw [add_comm, abs_sub_comm]
    exact this hv hu (by linarith) (le_of_not_ge hvu)
  set δ := u - 1
  have hc₁ := convexOn_klFun.2 (zero_le_one' ℝ) (by norm_num : (0 : ℝ) ≤ 2)
    (by linarith : 0 ≤ 1 - δ) (by linarith : 0 ≤ δ) (by ring)
  have hc₂ := convexOn_klFun.2 (zero_le_one' ℝ) (le_refl (0 : ℝ))
    (by linarith : 0 ≤ 1 - δ) (by linarith : 0 ≤ δ) (by ring)
  simp only [smul_eq_mul, klFun_one, klFun_zero, mul_zero, zero_add, add_zero, mul_one] at hc₁ hc₂
  rw [show 1 - δ + δ * 2 = u by linarith,
    show klFun 2 = 2 * Real.log 2 - 1 by rw [klFun_apply]; ring] at hc₁
  rw [show 1 - δ = v by linarith] at hc₂
  rw [abs_of_nonneg (by linarith : 0 ≤ u - v), show u - v = 2 * δ by linarith]
  linarith

private lemma ofReal_integral_abs_rnDeriv_sub_le_etvDist (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    let m := (2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν
    ENNReal.ofReal (∫ x, |(μ.rnDeriv m x).toReal - (ν.rnDeriv m x).toReal| ∂m) ≤
      etvDist μ ν := by
  intro m
  have hμm : μ ≪ m := ac_left_of_nnreal_smul_add (by norm_num)
  have hνm : ν ≪ m := ac_right_of_nnreal_smul_add (by norm_num)
  set u : α → ℝ := fun x ↦ (μ.rnDeriv m x).toReal
  set v : α → ℝ := fun x ↦ (ν.rnDeriv m x).toReal
  have hu_int : Integrable u m := Measure.integrable_toReal_rnDeriv
  have hv_int : Integrable v m := Measure.integrable_toReal_rnDeriv
  set E : Set α := {x | v x ≤ u x}
  have hE : MeasurableSet E := measurableSet_le (by fun_prop) (by fun_prop)
  have hsplit : (∫ x in E, |u x - v x| ∂m) + ∫ x in Eᶜ, |u x - v x| ∂m =
      ∫ x, |u x - v x| ∂m := integral_add_compl hE (hu_int.sub hv_int).abs
  have h_on_E : ∫ x in E, |u x - v x| ∂m = μ.real E - ν.real E := by
    have hcongr : EqOn (fun x ↦ |u x - v x|) (fun x ↦ u x - v x) E :=
      fun _ hx ↦ abs_of_nonneg (sub_nonneg.2 hx)
    rw [setIntegral_congr_fun hE hcongr, integral_sub hu_int.integrableOn hv_int.integrableOn,
      Measure.setIntegral_toReal_rnDeriv hμm E, Measure.setIntegral_toReal_rnDeriv hνm E]
  have h_on_Ec : ∫ x in Eᶜ, |u x - v x| ∂m = ν.real Eᶜ - μ.real Eᶜ := by
    have hcongr : EqOn (fun x ↦ |u x - v x|) (fun x ↦ v x - u x) Eᶜ := fun _ hx ↦
      (abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.2 (le_of_not_ge hx)))
    rw [setIntegral_congr_fun hE.compl hcongr,
      integral_sub hv_int.integrableOn hu_int.integrableOn,
      Measure.setIntegral_toReal_rnDeriv hνm Eᶜ, Measure.setIntegral_toReal_rnDeriv hμm Eᶜ]
  change ENNReal.ofReal (∫ x, |u x - v x| ∂m) ≤ etvDist μ ν
  rw [← hsplit, h_on_E, h_on_Ec,
    ENNReal.ofReal_add (h_on_E ▸ integral_nonneg fun _ ↦ abs_nonneg _)
      (h_on_Ec ▸ integral_nonneg fun _ ↦ abs_nonneg _),
    ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_sub _ measureReal_nonneg,
    ofReal_measureReal, ofReal_measureReal, ofReal_measureReal, ofReal_measureReal,
    etvDist_eq_iSup_sub_add_iSup_sub]
  exact add_le_add (le_iSup₂ (f := fun A (_ : MeasurableSet A) ↦ μ A - ν A) E hE)
    (le_iSup₂ (f := fun A (_ : MeasurableSet A) ↦ ν A - μ A) Eᶜ hE.compl)

/-- **Lin's total-variation upper bound on Jensen–Shannon divergence**: for arbitrary finite
measures $\mu$ and $\nu$ on a measurable space,
$D_{\mathrm{JS}}(\mu, \nu) \le \frac{\log 2}{2}\,\|\mu - \nu\|_{\mathrm{TV}}$. -/
theorem jensenShannonDiv_le_mul_etvDist {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    jensenShannonDiv μ ν ≤ ENNReal.ofReal (Real.log 2 / 2) * etvDist μ ν := by
  set m : Measure α := (2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν
  have hμm : μ ≪ m := ac_left_of_nnreal_smul_add (by norm_num)
  have hνm : ν ≪ m := ac_right_of_nnreal_smul_add (by norm_num)
  set u : α → ℝ := fun x ↦ (μ.rnDeriv m x).toReal
  set v : α → ℝ := fun x ↦ (ν.rnDeriv m x).toReal
  have hu_int : Integrable u m := Measure.integrable_toReal_rnDeriv
  have hv_int : Integrable v m := Measure.integrable_toReal_rnDeriv
  have huv_ae : ∀ᵐ x ∂m, u x + v x = 2 :=
    (rnDeriv_smul_add_toReal_ae μ ν 2⁻¹ 2⁻¹).mono fun x hx ↦ by
      change (2⁻¹ : ℝ) * u x + 2⁻¹ * v x = 1 at hx; linarith
  have hlog2 : 0 ≤ Real.log 2 / 2 := div_nonneg (Real.log_nonneg (by norm_num)) zero_le_two
  rw [jensenShannonDiv_def, klDiv_eq_lintegral_klFun_of_ac hμm,
    klDiv_eq_lintegral_klFun_of_ac hνm, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  calc ∫⁻ x, (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (klFun (u x)) +
          ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (klFun (v x))) ∂m
      ≤ ∫⁻ x, ENNReal.ofReal (Real.log 2 / 2 * |u x - v x|) ∂m :=
        lintegral_mono_ae <| huv_ae.mono fun x hx ↦ by
          have hku : 0 ≤ klFun (u x) := klFun_nonneg ENNReal.toReal_nonneg
          have hkv : 0 ≤ klFun (v x) := klFun_nonneg ENNReal.toReal_nonneg
          have hlhs : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (klFun (u x)) +
              ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (klFun (v x)) =
              ENNReal.ofReal ((2⁻¹ : ℝ) * klFun (u x) + 2⁻¹ * klFun (v x)) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
            congr 2 <;> rw [← NNReal.coe_ofNat, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]
          rw [hlhs]
          exact ENNReal.ofReal_le_ofReal
            (half_klFun_add_half_klFun_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg hx)
    _ = ENNReal.ofReal (Real.log 2 / 2) * ∫⁻ x, ENNReal.ofReal |u x - v x| ∂m := by
        simp_rw [ENNReal.ofReal_mul hlog2]; exact lintegral_const_mul _ (by fun_prop)
    _ = ENNReal.ofReal (Real.log 2 / 2) * ENNReal.ofReal (∫ x, |u x - v x| ∂m) := by
        congr 1
        exact (ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ |u x - v x|)
          (hu_int.sub hv_int).abs (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
    _ ≤ ENNReal.ofReal (Real.log 2 / 2) * etvDist μ ν := by
        gcongr; exact ofReal_integral_abs_rnDeriv_sub_le_etvDist μ ν

/-- **Mass upper bound on Jensen–Shannon divergence**: for any finite measures $\mu$ and $\nu$,
$D_{\mathrm{JS}}(\mu, \nu) \le \frac{\log 2}{2}(\mu(\mathcal{X}) + \nu(\mathcal{X}))$. -/
theorem jensenShannonDiv_le_ofReal_mul_add_measureReal {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    jensenShannonDiv μ ν ≤
      ENNReal.ofReal (Real.log 2 / 2 * (μ.real Set.univ + ν.real Set.univ)) := by
  have hlog2 : 0 ≤ Real.log 2 / 2 := div_nonneg (Real.log_nonneg (by norm_num)) zero_le_two
  calc jensenShannonDiv μ ν
      ≤ ENNReal.ofReal (Real.log 2 / 2) * etvDist μ ν := jensenShannonDiv_le_mul_etvDist
    _ ≤ ENNReal.ofReal (Real.log 2 / 2) * (μ Set.univ + ν Set.univ) := by
        gcongr; exact etvDist_le_add
    _ = ENNReal.ofReal (Real.log 2 / 2 * (μ.real Set.univ + ν.real Set.univ)) := by
        rw [ENNReal.ofReal_mul hlog2, ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
          ofReal_measureReal, ofReal_measureReal]

/-- **Universal finiteness of Jensen–Shannon divergence**: $D_{\mathrm{JS}}(\mu, \nu) \ne \infty$
for all finite measures $\mu$ and $\nu$, without any absolute-continuity assumption. -/
@[simp]
theorem jensenShannonDiv_ne_top {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    jensenShannonDiv μ ν ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top jensenShannonDiv_le_ofReal_mul_add_measureReal

/-- Strict finiteness $D_{\mathrm{JS}}(\mu, \nu) < \infty$ for arbitrary finite measures. -/
theorem jensenShannonDiv_lt_top {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    jensenShannonDiv μ ν < ∞ :=
  jensenShannonDiv_ne_top.lt_top

/-- **Sharp $\log 2$ upper bound on Jensen–Shannon divergence of probability measures**:
$D_{\mathrm{JS}}(\mu, \nu) \le \log 2$. -/
theorem jensenShannonDiv_le_ofReal_log_two {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : jensenShannonDiv μ ν ≤ ENNReal.ofReal (Real.log 2) := by
  refine jensenShannonDiv_le_ofReal_mul_add_measureReal.trans_eq ?_
  rw [probReal_univ, probReal_univ]; ring_nf

private lemma two_mul_etvDist_midpoint_right (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    2 * etvDist μ ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν) = etvDist μ ν := by
  set m : Measure α := (2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν
  have hmA (A : Set α) : 2 * m A = μ A + ν A := by
    simp only [m, Measure.add_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_add, ← mul_assoc]
    have h2 : (2 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.coe_one]
    rw [h2, one_mul, one_mul]
  have hsub₁ (A : Set α) : 2 * (μ A - m A) = μ A - ν A := by
    rw [ENNReal.mul_sub fun _ _ ↦ ENNReal.ofNat_ne_top, hmA A, two_mul]
    exact ENNReal.add_sub_add_eq_sub_left (measure_ne_top μ A)
  have hsub₂ (A : Set α) : 2 * (m A - μ A) = ν A - μ A := by
    rw [ENNReal.mul_sub fun _ _ ↦ ENNReal.ofNat_ne_top, hmA A, two_mul]
    exact ENNReal.add_sub_add_eq_sub_left (measure_ne_top μ A)
  rw [etvDist_eq_iSup_sub_add_iSup_sub, etvDist_eq_iSup_sub_add_iSup_sub, mul_add]
  congr 1 <;>
    · rw [ENNReal.mul_iSup]; refine iSup_congr fun A ↦ ?_
      rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
      first | exact hsub₁ A | exact hsub₂ A

/-- **Pinsker lower bound for Jensen–Shannon divergence**: for any probability measures $\mu$ and
$\nu$ on a measurable space,
$\|\mu - \nu\|_{\mathrm{TV}}^2 \le 8\,D_{\mathrm{JS}}(\mu, \nu)$. -/
theorem etvDist_sq_le_eight_mul_jensenShannonDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    etvDist μ ν ^ 2 ≤ 8 * jensenShannonDiv μ ν := by
  set m : Measure α := (2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν
  have hbound (ρ σ : Measure α) [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] :
      etvDist ρ σ ^ 2 ≤ 8 * klDiv ρ ((2⁻¹ : ℝ≥0) • ρ + (2⁻¹ : ℝ≥0) • σ) := by
    have : IsProbabilityMeasure ((2⁻¹ : ℝ≥0) • ρ + (2⁻¹ : ℝ≥0) • σ) :=
      isProbabilityMeasure_smul_add half_add_half_nnreal
    calc etvDist ρ σ ^ 2
        = 4 * etvDist ρ ((2⁻¹ : ℝ≥0) • ρ + (2⁻¹ : ℝ≥0) • σ) ^ 2 := by
          rw [← two_mul_etvDist_midpoint_right ρ σ]; ring
      _ ≤ 4 * (2 * klDiv ρ ((2⁻¹ : ℝ≥0) • ρ + (2⁻¹ : ℝ≥0) • σ)) := by
          gcongr; exact TauCeti.etvDist_sq_le_two_mul_klDiv
      _ = 8 * klDiv ρ ((2⁻¹ : ℝ≥0) • ρ + (2⁻¹ : ℝ≥0) • σ) := by ring
  have h₁ := hbound μ ν
  have h₂ : etvDist μ ν ^ 2 ≤ 8 * klDiv ν m := by
    simpa only [etvDist_comm, add_comm ((2⁻¹ : ℝ≥0) • ν)] using hbound ν μ
  have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, half_add_half_nnreal, ENNReal.coe_one]
  calc etvDist μ ν ^ 2
      = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * etvDist μ ν ^ 2 + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * etvDist μ ν ^ 2 := by
        rw [← add_mul, hhalf, one_mul]
    _ ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * (8 * klDiv μ m) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * (8 * klDiv ν m) := by
        gcongr
    _ = 8 * jensenShannonDiv μ ν := by rw [jensenShannonDiv_def]; ring

end JensenShannonDiv

/-! ### Non-vacuity and sharp attainment witnesses -/

section Witnesses

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Between a Dirac measure $\delta_x$ and its midpoint mixture
$\frac{1}{2}\delta_x + \frac{1}{2}\delta_y$ with a distinct point $y \ne x$, the Kullback–Leibler
divergence equals $\log 2$. -/
theorem klDiv_dirac_midpoint_of_ne {x y : α} (hxy : x ≠ y) :
    klDiv (Measure.dirac x) ((2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y) =
      ENNReal.ofReal (Real.log 2) := by
  set m : Measure α := (2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y
  have hac : Measure.dirac x ≪ m := ac_left_of_nnreal_smul_add (by norm_num)
  have hm_prob : IsProbabilityMeasure m := isProbabilityMeasure_smul_add half_add_half_nnreal
  have hmx : m {x} = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    simp [m, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton x), hxy.symm]
  have hmx0 : m {x} ≠ 0 := by rw [hmx]; norm_num
  have hllr : llr (Measure.dirac x) m x = Real.log 2 := by
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ x hmx0 (measure_ne_top m _),
      measureReal_def, measureReal_def, hmx,
      Measure.dirac_apply' _ (measurableSet_singleton x),
      Set.indicator_of_mem (Set.mem_singleton x)]
    norm_num
  rw [klDiv_of_ac_of_integrable hac (integrable_dirac (by simp)), integral_dirac,
    probReal_univ, probReal_univ, add_sub_cancel_right, hllr]

/-- **Sharp attainment of $\log 2$ for Jensen–Shannon divergence**: for any two distinct points
$x \ne y$ in a measurable space with measurable singletons,
$D_{\mathrm{JS}}(\delta_x, \delta_y) = \log 2$. -/
theorem jensenShannonDiv_dirac_of_ne {x y : α} (hxy : x ≠ y) :
    jensenShannonDiv (Measure.dirac x) (Measure.dirac y) = ENNReal.ofReal (Real.log 2) := by
  have h₂ : klDiv (Measure.dirac y)
      ((2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y) =
      ENNReal.ofReal (Real.log 2) := by
    rw [add_comm]; exact klDiv_dirac_midpoint_of_ne hxy.symm
  rw [jensenShannonDiv_def, klDiv_dirac_midpoint_of_ne hxy, h₂, ← add_mul, ← ENNReal.coe_add,
    half_add_half_nnreal, ENNReal.coe_one, one_mul]

/-- Strict positivity of Jensen–Shannon divergence between distinct Dirac point masses. -/
theorem jensenShannonDiv_dirac_pos_of_ne {x y : α} (hxy : x ≠ y) :
    0 < jensenShannonDiv (Measure.dirac x) (Measure.dirac y) := by
  rw [jensenShannonDiv_dirac_of_ne hxy, ENNReal.ofReal_pos]
  exact Real.log_pos (by norm_num)

/-- Between distinct Dirac point masses $x \ne y$, Jeffreys divergence equals $\infty$. -/
theorem jeffreysDiv_dirac_of_ne {x y : α} (hxy : x ≠ y) :
    jeffreysDiv (Measure.dirac x) (Measure.dirac y) = ∞ := by
  have hnot_ac : ¬ Measure.dirac x ≪ Measure.dirac y := fun hac ↦ by
    have hy0 : Measure.dirac y {x} = 0 := by
      simp [Measure.dirac_apply' _ (measurableSet_singleton x), hxy.symm]
    have hx1 : Measure.dirac x {x} = 1 := by
      simp [Measure.dirac_apply' _ (measurableSet_singleton x)]
    exact one_ne_zero (hx1.symm.trans (hac hy0))
  rw [jeffreysDiv_def, klDiv_of_not_ac hnot_ac, top_add]

/-- On every nontrivial measurable space with measurable singletons, there exist probability
measures attaining the universal upper bound $D_{\mathrm{JS}}(\mu, \nu) = \log 2 > 0$. -/
theorem exists_jensenShannonDiv_eq_ofReal_log_two [Nontrivial α] :
    ∃ μ ν : Measure α, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < jensenShannonDiv μ ν ∧ jensenShannonDiv μ ν = ENNReal.ofReal (Real.log 2) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  exact ⟨Measure.dirac x, Measure.dirac y, inferInstance, inferInstance,
    jensenShannonDiv_dirac_pos_of_ne hxy, jensenShannonDiv_dirac_of_ne hxy⟩

/-- On every nontrivial measurable space with measurable singletons, there exist probability
measures whose Jeffreys divergence is strictly positive and finite. -/
theorem exists_jeffreysDiv_pos_lt_top [Nontrivial α] :
    ∃ μ ν : Measure α, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < jeffreysDiv μ ν ∧ jeffreysDiv μ ν < ∞ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let ν : Measure α := (2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_smul_add half_add_half_nnreal
  let μ : Measure α := (2⁻¹ : ℝ≥0) • ν + (2⁻¹ : ℝ≥0) • Measure.dirac y
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_smul_add half_add_half_nnreal
  have hne : μ ≠ ν := fun h ↦ by
    have hx := congrArg (fun m : Measure α ↦ m {x}) h
    simp only [μ, ν, Measure.add_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton x), Set.mem_singleton_iff, hxy.symm,
      Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true, Pi.one_apply, mul_one,
      mul_zero, add_zero, ← ENNReal.coe_mul, ENNReal.coe_inj] at hx
    exact (by intro hc; have := congrArg NNReal.toReal hc; norm_num at this :
      (2⁻¹ * 2⁻¹ : ℝ≥0) ≠ 2⁻¹) hx
  have hpos : 0 < jeffreysDiv μ ν := pos_iff_ne_zero.2 (jeffreysDiv_eq_zero_iff.not.2 hne)
  have h₁ : klDiv μ ν ≠ ∞ := by
    have hle : klDiv μ ν ≤
        (2⁻¹ : ℝ≥0) * klDiv ν ν + (2⁻¹ : ℝ≥0) * klDiv (Measure.dirac y) ν := by
      simpa only [half_smul_add_half_smul_self] using
        klDiv_smul_add_smul_le_add (μ₁ := ν) (μ₂ := Measure.dirac y) (ν₁ := ν) (ν₂ := ν)
          half_add_half_nnreal
    have hyν : klDiv (Measure.dirac y) ν = ENNReal.ofReal (Real.log 2) := by
      dsimp [ν]; rw [add_comm]; exact klDiv_dirac_midpoint_of_ne hxy.symm
    rw [klDiv_self, mul_zero, zero_add, hyν] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hle
  have h₂ : klDiv ν μ ≠ ∞ := by
    have hhalf_ne : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
    have hmul_ne : (2⁻¹ : ℝ≥0) * klDiv ν μ ≠ ∞ :=
      ne_top_of_le_ne_top jensenShannonDiv_ne_top
        (le_self_add : (2⁻¹ : ℝ≥0) * klDiv ν μ ≤ jensenShannonDiv ν (Measure.dirac y))
    intro htop; rw [htop, ENNReal.mul_top hhalf_ne] at hmul_ne; exact hmul_ne rfl
  exact ⟨μ, ν, hμ_prob, hν_prob, hpos, (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩).lt_top⟩

end Witnesses

/-- Concrete attainment of $D_{\mathrm{JS}}(\delta_{\mathrm{false}}, \delta_{\mathrm{true}}) =
\log 2$ on `Bool`. -/
theorem jensenShannonDiv_dirac_bool_false_true :
    jensenShannonDiv (Measure.dirac false) (Measure.dirac true) = ENNReal.ofReal (Real.log 2) :=
  jensenShannonDiv_dirac_of_ne Bool.false_ne_true

/-- Concrete attainment of $D_{\mathrm{JS}}(\delta_0, \delta_1) = \log 2$ on $\mathbb{R}$. -/
theorem jensenShannonDiv_dirac_real_zero_one :
    jensenShannonDiv (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) =
      ENNReal.ofReal (Real.log 2) :=
  jensenShannonDiv_dirac_of_ne zero_ne_one

end InformationTheory

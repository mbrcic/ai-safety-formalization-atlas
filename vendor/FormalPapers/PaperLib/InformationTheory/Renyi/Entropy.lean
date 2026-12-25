module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.InformationTheory.KullbackLeibler.KLFun
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Shannon and Rényi Entropies

Discrete Rényi entropies $H_\alpha(p) \in [0, \infty]$ ($\alpha \in [0, \infty]$) on `PMF X` over
arbitrary types $X$, their Hartley ($\alpha = 0$), Shannon ($\alpha = 1$), and min-entropy
($\alpha = \infty$) specializations, and the independent product `PMF.prod` on `X × Y`.

## Main declarations

- `PMF.prod`, `InformationTheory.pmfShannonEntropy`, `InformationTheory.pmfMinEntropy`,
  `InformationTheory.pmfHartleyEntropy`, `InformationTheory.pmfRenyiEntropy`.
- `InformationTheory.exp_one_sub_mul_pmfRenyiEntropy`,
  `InformationTheory.pmfRenyiEntropy_eq_zero_iff`, `InformationTheory.pmfRenyiEntropy_anti`.
- `InformationTheory.pmfMinEntropy_le_pmfRenyiEntropy_ofReal`,
  `InformationTheory.pmfRenyiEntropy_ofReal_le_mul_pmfMinEntropy`,
  `InformationTheory.pmfRenyiEntropy_two_le_two_mul_pmfMinEntropy`.
- `InformationTheory.pmfRenyiEntropy_prod`, `InformationTheory.pmfRenyiEntropy_map_equiv`,
  `InformationTheory.pmfRenyiEntropy_le_log_card`,
  `InformationTheory.pmfRenyiEntropy_uniform_ofFintype`,
  `InformationTheory.pmfRenyiEntropy_one_bool`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PMF

variable {X Y : Type*}

/-- Independent product of `p : PMF X` and `q : PMF Y` with mass `p z.1 * q z.2` at `z`. -/
def prod (p : PMF X) (q : PMF Y) : PMF (X × Y) :=
  ⟨fun z ↦ p z.1 * q z.2, ENNReal.summable.hasSum_iff.2 <| by
    rw [ENNReal.tsum_prod']; simp only [ENNReal.tsum_mul_left, q.tsum_coe, mul_one, p.tsum_coe]⟩

/-- Definitional unfolding of the independent product `PMF.prod` as a mass function on `X × Y`. -/
lemma prod_def (p : PMF X) (q : PMF Y) : (p.prod q : X × Y → ℝ≥0∞) = fun z ↦ p z.1 * q z.2 := rfl

/-- Pointwise evaluation of the independent product `(p.prod q) z = p z.1 * q z.2`. -/
@[simp, grind =]
lemma prod_apply (p : PMF X) (q : PMF Y) (z : X × Y) : p.prod q z = p z.1 * q z.2 := rfl

/-- The support of the independent product `p.prod q` is the product `p.support ×ˢ q.support`. -/
@[simp] lemma support_prod (p : PMF X) (q : PMF Y) :
    (p.prod q).support = p.support ×ˢ q.support := by
  ext ⟨x, y⟩; simp [PMF.mem_support_iff, not_or]
end PMF

namespace InformationTheory
section Definitions

variable {X : Type*}

/-- Discrete Shannon entropy $H_1(p) = \sum_{x \in X} -p(x) \log p(x) \in [0, \infty]$ in nats. -/
def pmfShannonEntropy (p : PMF X) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal)

/-- Definitional unfolding of discrete Shannon entropy `pmfShannonEntropy p`. -/
lemma pmfShannonEntropy_def (p : PMF X) :
    pmfShannonEntropy p = ∑' x, ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) := rfl

/-- Discrete min-entropy $H_\infty(p) = -\log(\sup_{x \in X} p(x)) \in [0, \infty]$ in nats. -/
def pmfMinEntropy (p : PMF X) : ℝ≥0∞ := (-ENNReal.log (⨆ x, p x)).toENNReal

/-- Definitional unfolding of discrete min-entropy `pmfMinEntropy p`. -/
lemma pmfMinEntropy_def (p : PMF X) : pmfMinEntropy p = (-ENNReal.log (⨆ x, p x)).toENNReal := rfl

/-- Discrete Hartley entropy $H_0(p) = \log |p.\mathrm{support}| \in [0, \infty]$ in nats. -/
def pmfHartleyEntropy (p : PMF X) : ℝ≥0∞ := (ENNReal.log p.support.encard.toENNReal).toENNReal

/-- Definitional unfolding of discrete Hartley entropy `pmfHartleyEntropy p`. -/
lemma pmfHartleyEntropy_def (p : PMF X) :
    pmfHartleyEntropy p = (ENNReal.log p.support.encard.toENNReal).toENNReal := rfl

/-- Discrete Rényi entropy $H_\alpha(p) \in [0, \infty]$ of order $\alpha \in [0, \infty]$. -/
def pmfRenyiEntropy (α : ℝ≥0∞) (p : PMF X) : ℝ≥0∞ :=
  if α = 0 then pmfHartleyEntropy p else if α = 1 then pmfShannonEntropy p
  else if α = ∞ then pmfMinEntropy p
  else (((1 - α.toReal)⁻¹ : ℝ) * ENNReal.log (∑' x, p x ^ α.toReal)).toENNReal

/-- Definitional unfolding of discrete Rényi entropy `pmfRenyiEntropy α p`. -/
lemma pmfRenyiEntropy_def (α : ℝ≥0∞) (p : PMF X) :
    pmfRenyiEntropy α p = if α = 0 then pmfHartleyEntropy p else if α = 1 then pmfShannonEntropy p
      else if α = ∞ then pmfMinEntropy p
      else (((1 - α.toReal)⁻¹ : ℝ) * ENNReal.log (∑' x, p x ^ α.toReal)).toENNReal := rfl

/-- At order $\alpha = 0$, discrete Rényi entropy agrees with Hartley entropy
`pmfHartleyEntropy p`. -/
@[simp, grind =] lemma pmfRenyiEntropy_zero (p : PMF X) :
    pmfRenyiEntropy 0 p = pmfHartleyEntropy p := by simp [pmfRenyiEntropy]

/-- At order $\alpha = 1$, discrete Rényi entropy agrees with Shannon entropy
`pmfShannonEntropy p`. -/
@[simp, grind =] lemma pmfRenyiEntropy_one (p : PMF X) :
    pmfRenyiEntropy 1 p = pmfShannonEntropy p := by simp [pmfRenyiEntropy]

/-- At order $\alpha = \infty$, discrete Rényi entropy agrees with min-entropy
`pmfMinEntropy p`. -/
@[simp, grind =] lemma pmfRenyiEntropy_top (p : PMF X) :
    pmfRenyiEntropy ∞ p = pmfMinEntropy p := by simp [pmfRenyiEntropy]

/-- For $\alpha \in (0, 1) \cup (1, \infty)$,
$H_\alpha(p) = ((1 - \alpha)^{-1} \log \sum_x p(x)^\alpha)^+$. -/
@[simp, grind =]
lemma pmfRenyiEntropy_of_ne {α : ℝ≥0∞} (h0 : α ≠ 0) (h1 : α ≠ 1) (htop : α ≠ ∞) (p : PMF X) :
    pmfRenyiEntropy α p =
      (((1 - α.toReal)⁻¹ : ℝ) * ENNReal.log (∑' x, p x ^ α.toReal)).toENNReal := by
  simp [pmfRenyiEntropy, h0, h1, htop]
end Definitions
section BasicAPI

variable {X : Type*}

private lemma one_sub_inv_mul_eq (r x : ℝ) : (1 - r)⁻¹ * x = -(x / (r - 1)) := by
  rw [show 1 - r = -(r - 1) by ring, inv_neg, div_eq_inv_mul, neg_mul]

private lemma shannon_term_nonneg (p : PMF X) (x : X) :
    0 ≤ -(p x).toReal * Real.log (p x).toReal := by
  nlinarith [ENNReal.toReal_nonneg (a := p x),
    Real.log_nonpos ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x))]

private lemma iSup_apply_pos (p : PMF X) : 0 < ⨆ x, p x := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  exact ((p.apply_pos_iff a).mpr ha).trans_le (le_iSup (fun x ↦ p x) a)

private lemma iSup_apply_le_one (p : PMF X) : ⨆ x, p x ≤ 1 := iSup_le p.coe_le_one

private lemma iSup_apply_ne_top (p : PMF X) : ⨆ x, p x ≠ ∞ :=
  ((iSup_apply_le_one p).trans_lt ENNReal.one_lt_top).ne

private lemma pmfMinEntropy_eq_ofReal (p : PMF X) :
    pmfMinEntropy p = ENNReal.ofReal (-Real.log (⨆ x, p x).toReal) := by
  rw [pmfMinEntropy_def, ENNReal.log_pos_real (iSup_apply_pos p).ne' (iSup_apply_ne_top p)]; rfl

private lemma one_le_support_encard_toENNReal (p : PMF X) : 1 ≤ p.support.encard.toENNReal := by
  exact_mod_cast Set.one_le_encard_iff_nonempty.mpr p.support_nonempty

private lemma tsum_rpow_pos (r : ℝ) (p : PMF X) : 0 < ∑' x, p x ^ r := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  exact (ENNReal.rpow_pos ((p.apply_pos_iff a).mpr ha) (p.apply_ne_top a)).trans_le
    (ENNReal.le_tsum (f := fun x ↦ p x ^ r) a)

private lemma one_le_tsum_rpow_of_lt_one {r : ℝ} (hr1 : r < 1) (p : PMF X) :
    1 ≤ ∑' x, p x ^ r :=
  p.tsum_coe ▸ ENNReal.tsum_le_tsum fun x ↦ by
    simpa using ENNReal.rpow_le_rpow_of_exponent_ge (p.coe_le_one x) hr1.le

private lemma tsum_rpow_le_iSup_rpow_sub_one {r : ℝ} (hr : 1 < r) (p : PMF X) :
    ∑' x, p x ^ r ≤ (⨆ y, p y) ^ (r - 1) := by
  refine (ENNReal.tsum_le_tsum fun x : X ↦ ?_).trans_eq
    (by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul])
  by_cases hx : p x = 0
  · simp [hx, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hr)]
  · conv_lhs => rw [show r = 1 + (r - 1) by ring]
    rw [ENNReal.rpow_add 1 (r - 1) hx (p.apply_ne_top x), ENNReal.rpow_one]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.rpow_le_rpow (le_iSup (fun y ↦ p y) x) (sub_nonneg.mpr hr.le)) zero_le

private lemma tsum_rpow_le_one_of_one_lt {r : ℝ} (hr : 1 < r) (p : PMF X) : ∑' x, p x ^ r ≤ 1 :=
  (tsum_rpow_le_iSup_rpow_sub_one hr p).trans <|
    (ENNReal.rpow_le_rpow (iSup_apply_le_one p) (sub_nonneg.mpr hr.le)).trans_eq
      (ENNReal.one_rpow _)

private lemma iSup_rpow_le_tsum_rpow {r : ℝ} (hr : 0 < r) (p : PMF X) :
    (⨆ x, p x) ^ r ≤ ∑' x, p x ^ r := by
  by_contra! hlt
  obtain ⟨a, ha⟩ := lt_iSup_iff.mp <| (ENNReal.rpow_lt_rpow hlt (inv_pos.mpr hr)).trans_eq
    (by rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one])
  have hcontra : ∑' x, p x ^ r < p a ^ r := by
    simpa [← ENNReal.rpow_mul, inv_mul_cancel₀ hr.ne'] using ENNReal.rpow_lt_rpow ha hr
  exact (hcontra.trans_le (ENNReal.le_tsum (f := fun x ↦ p x ^ r) a)).false

private lemma pmfRenyiEntropy_eq_ofReal_of_one_lt {α : ℝ≥0∞} (h1 : 1 < α) (htop : α ≠ ∞)
    (p : PMF X) : pmfRenyiEntropy α p =
      ENNReal.ofReal ((1 - α.toReal)⁻¹ * Real.log (∑' x, p x ^ α.toReal).toReal) := by
  have hr : 1 < α.toReal := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr h1
  rw [pmfRenyiEntropy_of_ne (zero_lt_one.trans h1).ne' h1.ne' htop,
    ENNReal.log_pos_real (tsum_rpow_pos α.toReal p).ne'
      ((tsum_rpow_le_one_of_one_lt hr p).trans_lt ENNReal.one_lt_top).ne,
    ← EReal.coe_mul, EReal.real_coe_toENNReal]

private lemma renyi_ereal_nonneg {α : ℝ≥0∞} (h1 : α ≠ 1) (htop : α ≠ ∞) (p : PMF X) :
    0 ≤ (((1 - α.toReal)⁻¹ : ℝ) : EReal) * ENNReal.log (∑' x, p x ^ α.toReal) := by
  have hr1 : α.toReal ≠ 1 := fun heq ↦
    h1 (by rw [← ENNReal.ofReal_toReal htop, heq, ENNReal.ofReal_one])
  rcases lt_or_gt_of_ne hr1 with hr_lt | hr_gt
  · exact EReal.mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_nonneg.mpr hr_lt.le)))
      (ENNReal.zero_le_log_iff.mpr (one_le_tsum_rpow_of_lt_one hr_lt p))
  · have hS_le := tsum_rpow_le_one_of_one_lt hr_gt p
    rw [ENNReal.log_pos_real (tsum_rpow_pos α.toReal p).ne' (hS_le.trans_lt ENNReal.one_lt_top).ne,
      ← EReal.coe_mul, EReal.coe_nonneg]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hr_gt.le))
      (Real.log_nonpos ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top hS_le))

/-- Finite-type sum formula for discrete Shannon entropy. -/
theorem pmfShannonEntropy_fintype [Fintype X] (p : PMF X) :
    pmfShannonEntropy p = ENNReal.ofReal (∑ x, -(p x).toReal * Real.log (p x).toReal) := by
  rw [pmfShannonEntropy_def, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦ shannon_term_nonneg p x]

/-- Finite-type sum formula for discrete Rényi entropy of order $\alpha \notin \{0, 1, \infty\}$. -/
theorem pmfRenyiEntropy_fintype [Fintype X] {α : ℝ≥0∞} (h0 : α ≠ 0) (h1 : α ≠ 1) (htop : α ≠ ∞)
    (p : PMF X) : pmfRenyiEntropy α p =
      ENNReal.ofReal ((1 - α.toReal)⁻¹ * Real.log (∑ x, (p x).toReal ^ α.toReal)) := by
  have hr0 : 0 < α.toReal := ENNReal.toReal_pos h0 htop
  have hsum_eq : ∑' x, p x ^ α.toReal = ENNReal.ofReal (∑ x, (p x).toReal ^ α.toReal) := by
    rw [tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg fun x _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr0.le,
        ENNReal.ofReal_toReal (p.apply_ne_top x)]
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hsum_pos : 0 < ∑ x, (p x).toReal ^ α.toReal :=
    (Real.rpow_pos_of_pos (ENNReal.toReal_pos ((p.mem_support_iff a).mp ha) (p.apply_ne_top a))
      α.toReal).trans_le (Finset.single_le_sum
        (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) (Finset.mem_univ a))
  rw [pmfRenyiEntropy_of_ne h0 h1 htop, hsum_eq, ENNReal.log_ofReal_of_pos hsum_pos,
    ← EReal.coe_mul, EReal.real_coe_toENNReal]

/-- Discrete min-entropy $H_\infty(p)$ is finite for every probability mass function $p$. -/
theorem pmfMinEntropy_ne_top (p : PMF X) : pmfMinEntropy p ≠ ∞ :=
  pmfMinEntropy_eq_ofReal p ▸ ENNReal.ofReal_ne_top

/-- Discrete Rényi entropy $H_\alpha(p)$ is finite whenever $1 < \alpha$ (including $\infty$). -/
theorem pmfRenyiEntropy_ne_top_of_one_lt {α : ℝ≥0∞} (hα : 1 < α) (p : PMF X) :
    pmfRenyiEntropy α p ≠ ∞ := by
  by_cases htop : α = ∞
  · rw [htop, pmfRenyiEntropy_top]; exact pmfMinEntropy_ne_top p
  · rw [pmfRenyiEntropy_eq_ofReal_of_one_lt hα htop]; exact ENNReal.ofReal_ne_top

/-- Exponential reconstruction $\exp((1 - \alpha) H_\alpha(p)) = \sum_x p(x)^\alpha$ for
$\alpha \notin \{0, 1, \infty\}$. -/
theorem exp_one_sub_mul_pmfRenyiEntropy {α : ℝ≥0∞} (h0 : α ≠ 0) (h1 : α ≠ 1) (htop : α ≠ ∞)
    (p : PMF X) : EReal.exp (((1 - α.toReal : ℝ) : EReal) * (pmfRenyiEntropy α p : EReal)) =
      ∑' x, p x ^ α.toReal := by
  have hc : 1 - α.toReal ≠ 0 := sub_ne_zero.mpr fun heq ↦
    h1 (by rw [← ENNReal.ofReal_toReal htop, ← heq, ENNReal.ofReal_one])
  rw [pmfRenyiEntropy_of_ne h0 h1 htop, EReal.coe_toENNReal (renyi_ereal_nonneg h1 htop p),
    ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc, EReal.coe_one, one_mul, ENNReal.exp_log]
end BasicAPI
section PointMassAndZero

variable {X : Type*}

private lemma eq_pure_iff_apply_eq_one (p : PMF X) (a : X) : p = PMF.pure a ↔ p a = 1 := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  have hsupp : p.support = {a} := (p.apply_eq_one_iff a).mp h
  ext x; by_cases hxa : x = a
  · subst hxa; simp [h]
  · simp [(p.apply_eq_zero_iff x).mpr (by simp [hsupp, hxa]), PMF.pure_apply, hxa]

/-- Discrete Shannon entropy of a Dirac point mass `PMF.pure a` vanishes. -/
@[simp, grind =] lemma pmfShannonEntropy_pure (a : X) : pmfShannonEntropy (PMF.pure a) = 0 := by
  rw [pmfShannonEntropy_def]
  exact (tsum_congr fun x ↦ by by_cases hx : x = a <;> simp [PMF.pure_apply, hx]).trans tsum_zero

/-- Discrete min-entropy of a Dirac point mass `PMF.pure a` vanishes. -/
@[simp, grind =] lemma pmfMinEntropy_pure (a : X) : pmfMinEntropy (PMF.pure a) = 0 := by
  have hiSup : (⨆ x, PMF.pure a x) = 1 := le_antisymm (iSup_apply_le_one (PMF.pure a))
    (by simpa [PMF.pure_apply] using le_iSup (fun x ↦ PMF.pure a x) a)
  rw [pmfMinEntropy_def, hiSup]; simp

/-- Discrete Hartley entropy of a Dirac point mass `PMF.pure a` vanishes. -/
@[simp, grind =] lemma pmfHartleyEntropy_pure (a : X) : pmfHartleyEntropy (PMF.pure a) = 0 := by
  simp [pmfHartleyEntropy_def]

/-- Discrete Rényi entropy of a Dirac point mass `PMF.pure a` vanishes for every order
$\alpha \in [0, \infty]$. -/
@[simp, grind =]
lemma pmfRenyiEntropy_pure (α : ℝ≥0∞) (a : X) : pmfRenyiEntropy α (PMF.pure a) = 0 := by
  by_cases h0 : α = 0
  · simp [h0]
  by_cases h1 : α = 1
  · simp [h1]
  by_cases htop : α = ∞
  · simp [htop]
  have hr0 : 0 < α.toReal := ENNReal.toReal_pos h0 htop
  have htsum : (∑' x, (PMF.pure a x) ^ α.toReal) = 1 :=
    (tsum_eq_single a fun x hx ↦ by simp [PMF.pure_apply, hx, ENNReal.zero_rpow_of_pos hr0]).trans
      (by simp [PMF.pure_apply])
  rw [pmfRenyiEntropy_of_ne h0 h1 htop, htsum]; simp

/-- For every order $\alpha \in [0, \infty]$, $H_\alpha(p) = 0$ iff $p$ is a Dirac point mass. -/
theorem pmfRenyiEntropy_eq_zero_iff (α : ℝ≥0∞) (p : PMF X) :
    pmfRenyiEntropy α p = 0 ↔ ∃ a, p = PMF.pure a := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ pmfRenyiEntropy_pure α a⟩
  by_cases h0 : α = 0
  · rw [h0, pmfRenyiEntropy_zero, pmfHartleyEntropy_def, EReal.toENNReal_eq_zero_iff,
      ENNReal.log_le_zero_iff] at h
    rcases Set.encard_le_one_iff_eq.mp (by exact_mod_cast h) with hemp | ⟨a, ha⟩
    · exact (p.support_nonempty.ne_empty hemp).elim
    · exact ⟨a, (eq_pure_iff_apply_eq_one p a).mpr ((p.apply_eq_one_iff a).mpr ha)⟩
  by_cases h1 : α = 1
  · rw [h1, pmfRenyiEntropy_one, pmfShannonEntropy_def, ENNReal.tsum_eq_zero] at h
    obtain ⟨a, ha⟩ := p.support_nonempty
    refine ⟨a, (eq_pure_iff_apply_eq_one p a).mpr ?_⟩
    have hpa_pos := ENNReal.toReal_pos ((p.mem_support_iff a).mp ha) (p.apply_ne_top a)
    by_contra hne1
    have hlt1 : (p a).toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal (p.apply_ne_top a) ENNReal.one_ne_top).mpr
        (lt_of_le_of_ne (p.coe_le_one a) hne1)
    linarith [ENNReal.ofReal_eq_zero.mp (h a),
      mul_neg_of_pos_of_neg hpa_pos (Real.log_neg hpa_pos hlt1)]
  by_cases htop : α = ∞
  · rw [htop, pmfRenyiEntropy_top, pmfMinEntropy_eq_ofReal, ENNReal.ofReal_eq_zero] at h
    have hM_pos := ENNReal.toReal_pos (iSup_apply_pos p).ne' (iSup_apply_ne_top p)
    have hge1 : 1 ≤ ⨆ x, p x := ENNReal.ofReal_toReal (iSup_apply_ne_top p) ▸
      ENNReal.one_le_ofReal.mpr ((Real.log_nonneg_iff hM_pos).mp (by linarith))
    obtain ⟨a, ha⟩ :=
      lt_iSup_iff.mp ((ENNReal.inv_lt_one.mpr (by norm_num : (1 : ℝ≥0∞) < 2)).trans_le hge1)
    refine ⟨a, (eq_pure_iff_apply_eq_one p a).mpr (le_antisymm (p.coe_le_one a)
      (hge1.trans (iSup_le fun x ↦ ?_)))⟩
    classical
    by_cases hxa : x = a
    · simp [hxa]
    · have hpair : p a + p x ≤ 1 := by
        simpa [Finset.sum_pair (Ne.symm hxa), p.tsum_coe] using
          (ENNReal.sum_le_tsum ({a, x} : Finset X) (f := p))
      by_contra! hpx
      exact ((ENNReal.inv_two_add_inv_two.symm.trans_lt
        (ENNReal.add_lt_add ha (ha.trans hpx))).trans_le hpair).false
  have hexp := exp_one_sub_mul_pmfRenyiEntropy h0 h1 htop p
  rw [h, EReal.coe_ennreal_zero, mul_zero, EReal.exp_zero] at hexp
  have htsum : ∑' x, p x ^ α.toReal = 1 := hexp.symm
  have hr1 : α.toReal ≠ 1 := fun heq ↦
    h1 (by rw [← ENNReal.ofReal_toReal htop, heq, ENNReal.ofReal_one])
  obtain ⟨a, ha⟩ := p.support_nonempty
  refine ⟨a, (eq_pure_iff_apply_eq_one p a).mpr ?_⟩
  have hpa_pos : 0 < p a := (p.apply_pos_iff a).mpr ha
  by_contra hne1; classical
  have hpa_lt1 : p a < 1 := lt_of_le_of_ne (p.coe_le_one a) hne1
  have hsplit_le : ∀ {f g : X → ℝ≥0∞}, (∀ x, f x ≤ g x) → f a < g a → ∑' x, g x = 1 →
      ∑' x, f x < 1 := fun {f g} hfg hlt hg1 ↦ by
    have hrest : ∑' x, (if x = a then 0 else f x) ≤ ∑' x, (if x = a then 0 else g x) :=
      ENNReal.tsum_le_tsum fun x ↦ by split_ifs <;> [exact le_rfl; exact hfg x]
    have hfin : ∑' x, (if x = a then 0 else f x) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (hrest.trans (hg1 ▸ ENNReal.tsum_le_tsum fun x ↦ by split_ifs <;> simp))
    calc
      ∑' x, f x = f a + ∑' x, (if x = a then 0 else f x) := ENNReal.tsum_eq_add_tsum_ite (f := f) a
      _ < g a + ∑' x, (if x = a then 0 else f x) := ENNReal.add_lt_add_right hfin hlt
      _ ≤ g a + ∑' x, (if x = a then 0 else g x) := by gcongr
      _ = 1 := (ENNReal.tsum_eq_add_tsum_ite (f := g) a).symm.trans hg1
  rcases lt_or_gt_of_ne hr1 with hr_lt | hr_gt
  · exact (p.tsum_coe.symm.trans_lt <| hsplit_le
      (fun x ↦ by simpa using ENNReal.rpow_le_rpow_of_exponent_ge (p.coe_le_one x) hr_lt.le)
      (by simpa using ENNReal.rpow_lt_rpow_of_exponent_gt hpa_pos hpa_lt1 hr_lt) htsum).false
  · exact (htsum.symm.trans_lt <| hsplit_le
      (fun x ↦ by simpa using ENNReal.rpow_le_rpow_of_exponent_ge (p.coe_le_one x) hr_gt.le)
      (by simpa using ENNReal.rpow_lt_rpow_of_exponent_gt hpa_pos hpa_lt1 hr_gt) p.tsum_coe).false
end PointMassAndZero
section SandwichAndAntotonicity

variable {X : Type*}

private lemma tsum_rpow_le_mul_rpow_aux [MeasurableSpace X] [MeasurableSingletonClass X]
    (htop : ∀ s : Set X, MeasurableSet s) (f g : X → ℝ≥0∞) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∑' x, f x ^ a * g x ^ b ≤ (∑' x, f x) ^ a * (∑' x, g x) ^ b :=
  lintegral_count (f := fun x ↦ f x ^ a * g x ^ b) ▸ lintegral_count (f := f) ▸
    lintegral_count (f := g) ▸ ENNReal.lintegral_mul_norm_pow_le
      ((show Measurable f from fun _ _ ↦ htop _).aemeasurable)
      ((show Measurable g from fun _ _ ↦ htop _).aemeasurable) ha hb hab

private lemma tsum_rpow_le_mul_rpow (f g : X → ℝ≥0∞) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∑' x, f x ^ a * g x ^ b ≤ (∑' x, f x) ^ a * (∑' x, g x) ^ b :=
  @tsum_rpow_le_mul_rpow_aux X (⊤ : MeasurableSpace X)
    (@MeasurableSingletonClass.mk X (⊤ : MeasurableSpace X) fun _ ↦ trivial)
    (fun _ ↦ trivial) f g a b ha hb hab

private lemma tsum_rpow_le_support_encard_rpow_aux [MeasurableSpace X] [MeasurableSingletonClass X]
    (htop : ∀ s : Set X, MeasurableSet s) (p : PMF X) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑' x, p x ^ r ≤ p.support.encard.toENNReal ^ (1 - r) := by
  let μ : Measure X := Measure.count.restrict p.support
  have hle := ENNReal.lintegral_mul_norm_pow_le
    ((show Measurable (Function.const X (1 : ℝ≥0∞)) from fun _ _ ↦ htop _).aemeasurable (μ := μ))
    ((show Measurable p from fun _ _ ↦ htop _).aemeasurable (μ := μ))
    (sub_nonneg.mpr hr1.le) hr0.le (sub_add_cancel 1 r)
  have hlhs : ∫⁻ x, Function.const X (1 : ℝ≥0∞) x ^ (1 - r) * p x ^ r ∂μ = ∑' x, p x ^ r := by
    rw [← lintegral_indicator (htop p.support), lintegral_count]
    exact tsum_congr fun x ↦ by
      by_cases hx : x ∈ p.support <;>
        simp [hx, (p.apply_eq_zero_iff x).mpr, ENNReal.zero_rpow_of_pos hr0]
  have hμ : μ Set.univ = p.support.encard.toENNReal := by
    rw [Measure.restrict_apply_univ, Measure.count_apply (htop p.support)]
  have hrhs2 : ∫⁻ x, p x ∂μ = 1 := by
    rw [← lintegral_indicator (htop p.support), lintegral_count]
    exact (tsum_congr fun x ↦ by
      by_cases hx : x ∈ p.support <;> simp [hx, (p.apply_eq_zero_iff x).mpr]).trans p.tsum_coe
  rw [hlhs, hrhs2] at hle; simpa [hμ] using hle

private lemma tsum_rpow_le_support_encard_rpow (p : PMF X) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑' x, p x ^ r ≤ p.support.encard.toENNReal ^ (1 - r) :=
  @tsum_rpow_le_support_encard_rpow_aux X (⊤ : MeasurableSpace X)
    (@MeasurableSingletonClass.mk X (⊤ : MeasurableSpace X) fun _ ↦ trivial)
    (fun _ ↦ trivial) p r hr0 hr1

private lemma tsum_rpow_interp_one (p : PMF X) {r : ℝ} (hr0 : 0 < r) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∑' x, p x ^ (θ * r + (1 - θ)) ≤ (∑' x, p x ^ r) ^ θ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hpoint : ∀ x, p x ^ (θ * r + (1 - θ)) = (p x ^ r) ^ θ * p x ^ (1 - θ) := fun x ↦ by
    by_cases hx : p x = 0
    · simp [hx, ENNReal.zero_rpow_of_pos (add_pos (mul_pos hθ0 hr0) h1θ),
        ENNReal.zero_rpow_of_pos hr0, ENNReal.zero_rpow_of_pos hθ0, ENNReal.zero_rpow_of_pos h1θ]
    · rw [← ENNReal.rpow_mul, mul_comm r θ,
        ← ENNReal.rpow_add (θ * r) (1 - θ) hx (p.apply_ne_top x)]
  simp_rw [hpoint]
  exact (tsum_rpow_le_mul_rpow (fun x ↦ p x ^ r) p hθ0.le h1θ.le (add_sub_cancel θ 1)).trans_eq
    (by rw [p.tsum_coe, ENNReal.one_rpow, mul_one])

private lemma renyi_le_hartley_of_lt_one {α : ℝ≥0∞} (h0 : α ≠ 0) (h1 : α < 1) (p : PMF X) :
    pmfRenyiEntropy α p ≤ pmfHartleyEntropy p := by
  have htop : α ≠ ∞ := (h1.trans ENNReal.one_lt_top).ne
  have hr0 := ENNReal.toReal_pos h0 htop
  have hr1 : α.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr h1
  have hc : 0 < 1 - α.toReal := sub_pos.mpr hr1
  have hle := ENNReal.log_monotone (tsum_rpow_le_support_encard_rpow p hr0 hr1)
  rw [ENNReal.log_rpow] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr (inv_nonneg.mpr hc.le))
  rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul] at hmul
  rw [pmfRenyiEntropy_of_ne h0 h1.ne htop, pmfHartleyEntropy_def]
  exact EReal.toENNReal_le_toENNReal hmul

private lemma renyi_anti_lt_one {α β : ℝ≥0∞} (ha0 : α ≠ 0) (hab : α < β) (hb1 : β < 1)
    (p : PMF X) : pmfRenyiEntropy β p ≤ pmfRenyiEntropy α p := by
  have hatop : α ≠ ∞ := (hab.trans (hb1.trans ENNReal.one_lt_top)).ne
  have hbtop : β ≠ ∞ := (hb1.trans ENNReal.one_lt_top).ne
  have hb0 : β ≠ 0 := ((pos_iff_ne_zero.mpr ha0).trans hab).ne'
  have ha_pos := ENNReal.toReal_pos ha0 hatop
  have hab_r := (ENNReal.toReal_lt_toReal hatop hbtop).mpr hab
  have hb1_r : β.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hbtop ENNReal.one_ne_top).mpr hb1
  have h1a := sub_pos.mpr (hab_r.trans hb1_r); have h1b := sub_pos.mpr hb1_r
  let θ : ℝ := (1 - β.toReal) / (1 - α.toReal)
  have hθ0 : 0 < θ := div_pos h1b h1a; have hθ1 : θ < 1 := (div_lt_one h1a).mpr (by linarith)
  have hinterp_eq : θ * α.toReal + (1 - θ) = β.toReal := by dsimp [θ]; field_simp [h1a.ne']; ring
  have hlog := ENNReal.log_monotone (hinterp_eq ▸ tsum_rpow_interp_one p ha_pos hθ0 hθ1)
  rw [ENNReal.log_rpow] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (inv_nonneg.mpr h1b.le))
  have hθ_eq : (1 - β.toReal)⁻¹ * θ = (1 - α.toReal)⁻¹ := by
    dsimp [θ]; field_simp [h1a.ne', h1b.ne']
  rw [← mul_assoc, ← EReal.coe_mul, hθ_eq] at hmul
  rw [pmfRenyiEntropy_of_ne hb0 hb1.ne hbtop, pmfRenyiEntropy_of_ne ha0 (hab.trans hb1).ne hatop]
  exact EReal.toENNReal_le_toENNReal hmul

private lemma renyi_anti_one_lt {α β : ℝ≥0∞} (ha1 : 1 < α) (hab : α < β) (hbtop : β ≠ ∞)
    (p : PMF X) : pmfRenyiEntropy β p ≤ pmfRenyiEntropy α p := by
  have hatop : α ≠ ∞ := (hab.trans (lt_top_iff_ne_top.mpr hbtop)).ne
  have ha1_r : 1 < α.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hatop).mpr ha1
  have hab_r := (ENNReal.toReal_lt_toReal hatop hbtop).mpr hab; have hb1_r := ha1_r.trans hab_r
  have ha_sub := sub_pos.mpr ha1_r; have hb_sub := sub_pos.mpr hb1_r
  let θ : ℝ := (α.toReal - 1) / (β.toReal - 1)
  have hθ0 : 0 < θ := div_pos ha_sub hb_sub
  have hθ1 : θ < 1 := (div_lt_one hb_sub).mpr (by linarith)
  have hinterp_eq : θ * β.toReal + (1 - θ) = α.toReal := by dsimp [θ]; field_simp [hb_sub.ne']; ring
  have htsum := hinterp_eq ▸ tsum_rpow_interp_one p (zero_lt_one.trans hb1_r) hθ0 hθ1
  have hSa_pos := ENNReal.toReal_pos (tsum_rpow_pos α.toReal p).ne'
    ((tsum_rpow_le_one_of_one_lt ha1_r p).trans_lt ENNReal.one_lt_top).ne
  have hSb_ne_top := ((tsum_rpow_le_one_of_one_lt hb1_r p).trans_lt ENNReal.one_lt_top).ne
  have hSb_pos := ENNReal.toReal_pos (tsum_rpow_pos β.toReal p).ne' hSb_ne_top
  have hreal_le : (∑' x, p x ^ α.toReal).toReal ≤ (∑' x, p x ^ β.toReal).toReal ^ θ := by
    rw [ENNReal.toReal_rpow]
    exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hθ0.le hSb_ne_top) htsum
  have hlog : Real.log (∑' x, p x ^ α.toReal).toReal ≤
      θ * Real.log (∑' x, p x ^ β.toReal).toReal := by
    rw [← Real.log_rpow hSb_pos θ]; exact Real.log_le_log hSa_pos hreal_le
  have hdiv := (div_le_div_of_nonneg_right hlog ha_sub.le).trans_eq
    (show θ * Real.log (∑' x, p x ^ β.toReal).toReal / (α.toReal - 1) =
      Real.log (∑' x, p x ^ β.toReal).toReal / (β.toReal - 1) by
      dsimp [θ]; field_simp [ha_sub.ne', hb_sub.ne'])
  rw [pmfRenyiEntropy_eq_ofReal_of_one_lt (ha1.trans hab) hbtop,
    pmfRenyiEntropy_eq_ofReal_of_one_lt ha1 hatop]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_sub_inv_mul_eq, one_sub_inv_mul_eq]; linarith

private lemma klFun_tilted_ineq (p : PMF X) {Z_r r : ℝ} (hr0 : 0 < r) (hZ : 0 < Z_r) (x : X) :
    0 ≤ (p x).toReal * Real.log Z_r + (1 - r) * (p x).toReal * Real.log (p x).toReal +
      (p x).toReal ^ r / Z_r - (p x).toReal := by
  let t : ℝ := (p x).toReal
  by_cases ht0 : t = 0
  · simp [t, ht0, Real.zero_rpow hr0.ne']
  · have ht : 0 < t := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ht0)
    let s : ℝ := t ^ r / Z_r; let w : ℝ := Z_r * t ^ (1 - r)
    have hs : 0 ≤ s := div_nonneg (Real.rpow_nonneg ht.le _) hZ.le
    have hw : 0 < w := mul_pos hZ (Real.rpow_pos_of_pos ht _)
    have hsw : s * w = t := by
      dsimp [s, w]
      calc (t ^ r / Z_r) * (Z_r * t ^ (1 - r)) = (t ^ r * t ^ (1 - r)) * (Z_r / Z_r) := by ring
        _ = t := by rw [← Real.rpow_add ht, add_sub_cancel, Real.rpow_one, div_self hZ.ne', mul_one]
    have hlogw : Real.log w = Real.log Z_r + (1 - r) * Real.log t := by
      dsimp [w]; rw [Real.log_mul hZ.ne' (Real.rpow_pos_of_pos ht _).ne', Real.log_rpow ht]
    have hkl : 0 ≤ s * klFun w := mul_nonneg hs (klFun_nonneg hw.le)
    rw [klFun_apply] at hkl
    have hid : s * (w * Real.log w + 1 - w) =
        t * Real.log Z_r + (1 - r) * t * Real.log t + s - t := by
      calc s * (w * Real.log w + 1 - w) = (s * w) * Real.log w + s - s * w := by ring
        _ = t * Real.log Z_r + (1 - r) * t * Real.log t + s - t := by rw [hsw, hlogw]; ring
    dsimp [t, s] at hid ⊢; linarith

private lemma tsum_ofReal_add {f g : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    ∑' x, ENNReal.ofReal (f x + g x) =
      (∑' x, ENNReal.ofReal (f x)) + ∑' x, ENNReal.ofReal (g x) :=
  (tsum_congr fun x ↦ ENNReal.ofReal_add (hf x) (hg x)).trans ENNReal.tsum_add

private lemma tsum_ofReal_mul_pmf (p : PMF X) (d : ℝ) :
    ∑' x, ENNReal.ofReal ((p x).toReal * d) = ENNReal.ofReal d := by
  refine (tsum_congr fun x ↦ ?_).trans (by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul])
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top x)]

private lemma tsum_ofReal_shannon_mul (p : PMF X) {c : ℝ} (hc : 0 ≤ c) :
    ∑' x, ENNReal.ofReal (c * (-(p x).toReal * Real.log (p x).toReal)) =
      ENNReal.ofReal c * pmfShannonEntropy p := by
  refine (tsum_congr fun x ↦ ENNReal.ofReal_mul hc).trans ?_
  rw [ENNReal.tsum_mul_left, ← pmfShannonEntropy_def]

private lemma tsum_ofReal_rpow_div_eq_one (p : PMF X) {r : ℝ} (hr0 : 0 < r)
    (hZ_top : ∑' x, p x ^ r ≠ ∞) :
    ∑' x, ENNReal.ofReal ((p x).toReal ^ r / (∑' y, p y ^ r).toReal) = 1 := by
  let Z : ℝ≥0∞ := ∑' y, p y ^ r
  have hZr_pos : 0 < Z.toReal := ENNReal.toReal_pos (tsum_rpow_pos r p).ne' hZ_top
  have hcongr : ∑' x, ENNReal.ofReal ((p x).toReal ^ r / Z.toReal) =
      ∑' x, p x ^ r * ENNReal.ofReal Z.toReal⁻¹ :=
    tsum_congr fun x ↦ by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr0.le,
        ENNReal.ofReal_toReal (p.apply_ne_top x)]
  rw [hcongr, ENNReal.tsum_mul_right, ← ENNReal.ofReal_toReal hZ_top,
    ← ENNReal.ofReal_mul hZr_pos.le, mul_inv_cancel₀ hZr_pos.ne', ENNReal.ofReal_one]

private lemma shannon_le_renyi_of_lt_one {α : ℝ≥0∞} (h0 : α ≠ 0) (h1 : α < 1) (p : PMF X) :
    pmfShannonEntropy p ≤ pmfRenyiEntropy α p := by
  have htop : α ≠ ∞ := (h1.trans ENNReal.one_lt_top).ne
  have hr0 := ENNReal.toReal_pos h0 htop
  have hr1 : α.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr h1
  have hc : 0 < 1 - α.toReal := sub_pos.mpr hr1
  let Z : ℝ≥0∞ := ∑' x, p x ^ α.toReal
  by_cases hZ_top : Z = ∞
  · rw [pmfRenyiEntropy_of_ne h0 h1.ne htop, show (∑' x, p x ^ α.toReal) = ∞ from hZ_top,
      ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hc), EReal.toENNReal_top]
    exact le_top
  have hZr_ge1 : 1 ≤ Z.toReal := by
    simpa using ENNReal.toReal_mono hZ_top (one_le_tsum_rpow_of_lt_one hr1 p)
  have hZr_pos : 0 < Z.toReal := zero_lt_one.trans_le hZr_ge1
  have hlhs := (tsum_ofReal_add (fun x ↦ mul_nonneg hc.le (shannon_term_nonneg p x))
    (fun x ↦ mul_nonneg (ENNReal.toReal_nonneg (a := p x)) zero_le_one)).trans
      (by rw [tsum_ofReal_shannon_mul p hc.le, tsum_ofReal_mul_pmf p 1, ENNReal.ofReal_one])
  have hrhs := (tsum_ofReal_add
    (fun x ↦ mul_nonneg (ENNReal.toReal_nonneg (a := p x)) (Real.log_nonneg hZr_ge1))
    (fun x ↦ div_nonneg (Real.rpow_nonneg (ENNReal.toReal_nonneg (a := p x)) α.toReal)
      hZr_pos.le)).trans
      (by rw [tsum_ofReal_mul_pmf p (Real.log Z.toReal),
        tsum_ofReal_rpow_div_eq_one p hr0 hZ_top])
  have hmul_le := (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp
    (hlhs.symm.trans_le ((ENNReal.tsum_le_tsum fun x ↦ ENNReal.ofReal_le_ofReal
      (by linarith [klFun_tilted_ineq p hr0 hZr_pos x])).trans_eq hrhs))
  rw [pmfRenyiEntropy_of_ne h0 h1.ne htop,
    ENNReal.log_pos_real (tsum_rpow_pos α.toReal p).ne' hZ_top,
    ← EReal.coe_mul, EReal.real_coe_toENNReal, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  calc
    pmfShannonEntropy p = ENNReal.ofReal (1 - α.toReal)⁻¹ *
        (ENNReal.ofReal (1 - α.toReal) * pmfShannonEntropy p) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne',
        ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (1 - α.toReal)⁻¹ * ENNReal.ofReal (Real.log Z.toReal) :=
      mul_le_mul_of_nonneg_left hmul_le zero_le

private lemma renyi_le_shannon_of_one_lt {α : ℝ≥0∞} (h1 : 1 < α) (htop : α ≠ ∞) (p : PMF X) :
    pmfRenyiEntropy α p ≤ pmfShannonEntropy p := by
  have hr1 : 1 < α.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr h1
  have hr0 := zero_lt_one.trans hr1; have hc : 0 < α.toReal - 1 := sub_pos.mpr hr1
  let Z : ℝ≥0∞ := ∑' x, p x ^ α.toReal
  have hZ_le1 := tsum_rpow_le_one_of_one_lt hr1 p
  have hZ_ne_top := (hZ_le1.trans_lt ENNReal.one_lt_top).ne
  have hZr_pos := ENNReal.toReal_pos (tsum_rpow_pos α.toReal p).ne' hZ_ne_top
  have hneglogZ_nn : 0 ≤ -Real.log Z.toReal :=
    neg_nonneg.mpr (Real.log_nonpos hZr_pos.le (ENNReal.toReal_mono ENNReal.one_ne_top hZ_le1))
  have hlhs : ∑' x, ENNReal.ofReal ((p x).toReal * (-Real.log Z.toReal + 1)) =
      ENNReal.ofReal (-Real.log Z.toReal) + 1 := by
    rw [tsum_ofReal_mul_pmf p (-Real.log Z.toReal + 1),
      ENNReal.ofReal_add hneglogZ_nn zero_le_one, ENNReal.ofReal_one]
  have hrhs := (tsum_ofReal_add (fun x ↦ mul_nonneg hc.le (shannon_term_nonneg p x))
    (fun x ↦ div_nonneg (Real.rpow_nonneg (ENNReal.toReal_nonneg (a := p x)) α.toReal)
      hZr_pos.le)).trans
      (by rw [tsum_ofReal_shannon_mul p hc.le, tsum_ofReal_rpow_div_eq_one p hr0 hZ_ne_top])
  have hmul_le := (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp
    (hlhs.symm.trans_le ((ENNReal.tsum_le_tsum fun x ↦ ENNReal.ofReal_le_ofReal
      (by linarith [klFun_tilted_ineq p hr0 hZr_pos x])).trans_eq hrhs))
  rw [pmfRenyiEntropy_eq_ofReal_of_one_lt h1 htop,
    show (1 - α.toReal)⁻¹ * Real.log Z.toReal = (α.toReal - 1)⁻¹ * (-Real.log Z.toReal) by
      rw [one_sub_inv_mul_eq, div_eq_inv_mul, ← mul_neg],
    ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  calc
    ENNReal.ofReal (α.toReal - 1)⁻¹ * ENNReal.ofReal (-Real.log Z.toReal) ≤
        ENNReal.ofReal (α.toReal - 1)⁻¹ *
          (ENNReal.ofReal (α.toReal - 1) * pmfShannonEntropy p) :=
      mul_le_mul_of_nonneg_left hmul_le zero_le
    _ = pmfShannonEntropy p := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne',
        ENNReal.ofReal_one, one_mul]

/-- Lower min-entropy bound: for every real order $r > 1$, $H_\infty(p) \le H_r(p)$. -/
theorem pmfMinEntropy_le_pmfRenyiEntropy_ofReal {r : ℝ} (hr : 1 < r) (p : PMF X) :
    pmfMinEntropy p ≤ pmfRenyiEntropy (ENNReal.ofReal r) p := by
  rw [pmfMinEntropy_eq_ofReal,
    pmfRenyiEntropy_eq_ofReal_of_one_lt (ENNReal.one_lt_ofReal.mpr hr) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (zero_lt_one.trans hr).le]
  have hM_pos := ENNReal.toReal_pos (iSup_apply_pos p).ne' (iSup_apply_ne_top p)
  have hZ_pos := ENNReal.toReal_pos (tsum_rpow_pos r p).ne'
    ((tsum_rpow_le_one_of_one_lt hr p).trans_lt ENNReal.one_lt_top).ne
  have hZ_le : (∑' x, p x ^ r).toReal ≤ (⨆ x, p x).toReal ^ (r - 1) := by
    rw [ENNReal.toReal_rpow]
    exact ENNReal.toReal_mono
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hr.le) (iSup_apply_ne_top p))
      (tsum_rpow_le_iSup_rpow_sub_one hr p)
  have hlog : Real.log (∑' x, p x ^ r).toReal ≤ (r - 1) * Real.log (⨆ x, p x).toReal := by
    rw [← Real.log_rpow hM_pos (r - 1)]; exact Real.log_le_log hZ_pos hZ_le
  have hdiv : Real.log (∑' x, p x ^ r).toReal / (r - 1) ≤ Real.log (⨆ x, p x).toReal :=
    (div_le_iff₀ (sub_pos.mpr hr)).mpr (by linarith)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_sub_inv_mul_eq]; linarith

/-- Upper min-entropy sandwich bound: for $r > 1$, $H_r(p) \le \frac{r}{r - 1} H_\infty(p)$. -/
theorem pmfRenyiEntropy_ofReal_le_mul_pmfMinEntropy {r : ℝ} (hr : 1 < r) (p : PMF X) :
    pmfRenyiEntropy (ENNReal.ofReal r) p ≤ ENNReal.ofReal (r / (r - 1)) * pmfMinEntropy p := by
  have hr0 := zero_lt_one.trans hr; have hc := sub_pos.mpr hr
  rw [pmfMinEntropy_eq_ofReal,
    pmfRenyiEntropy_eq_ofReal_of_one_lt (ENNReal.one_lt_ofReal.mpr hr) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr0.le, ← ENNReal.ofReal_mul (div_nonneg hr0.le hc.le)]
  have hM_pos := ENNReal.toReal_pos (iSup_apply_pos p).ne' (iSup_apply_ne_top p)
  have hZ_ne_top := ((tsum_rpow_le_one_of_one_lt hr p).trans_lt ENNReal.one_lt_top).ne
  have hle_Z : (⨆ x, p x).toReal ^ r ≤ (∑' x, p x ^ r).toReal := by
    rw [ENNReal.toReal_rpow]; exact ENNReal.toReal_mono hZ_ne_top (iSup_rpow_le_tsum_rpow hr0 p)
  have hlog : r * Real.log (⨆ x, p x).toReal ≤ Real.log (∑' x, p x ^ r).toReal := by
    rw [← Real.log_rpow hM_pos r]; exact Real.log_le_log (Real.rpow_pos_of_pos hM_pos r) hle_Z
  have hdiv := div_le_div_of_nonneg_right hlog hc.le
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_sub_inv_mul_eq, show r / (r - 1) * -Real.log (⨆ x, p x).toReal =
    -(r * Real.log (⨆ x, p x).toReal / (r - 1)) by ring]
  linarith

/-- Collision-entropy specialization ($r = 2$): $H_2(p) \le 2 H_\infty(p)$. -/
theorem pmfRenyiEntropy_two_le_two_mul_pmfMinEntropy (p : PMF X) :
    pmfRenyiEntropy 2 p ≤ 2 * pmfMinEntropy p := by
  simpa only [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,
    show ENNReal.ofReal ((2 : ℝ) / (2 - 1)) = (2 : ℝ≥0∞) by norm_num] using
    pmfRenyiEntropy_ofReal_le_mul_pmfMinEntropy (r := 2) (by norm_num) p

/-- Order antotonicity of discrete Rényi entropy on $[0, \infty]$. -/
theorem pmfRenyiEntropy_anti (p : PMF X) :
    Antitone (fun α : ℝ≥0∞ ↦ pmfRenyiEntropy α p) := by
  intro α β hab; dsimp only
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  have h_one_le : ∀ γ : ℝ≥0∞, 1 ≤ γ → pmfRenyiEntropy γ p ≤ pmfShannonEntropy p := fun γ hγ ↦ by
    rcases eq_or_lt_of_le hγ with rfl | hγ1
    · simp
    · by_cases hγtop : γ = ∞
      · rw [hγtop, pmfRenyiEntropy_top]
        exact (pmfMinEntropy_le_pmfRenyiEntropy_ofReal (r := 2) (by norm_num) p).trans
          (renyi_le_shannon_of_one_lt (by norm_num) (by simp) p)
      · exact renyi_le_shannon_of_one_lt hγ1 hγtop p
  by_cases ha0 : α = 0
  · subst ha0; rw [pmfRenyiEntropy_zero]
    rcases lt_or_ge β 1 with hb1 | hb1
    · exact renyi_le_hartley_of_lt_one hlt.ne' hb1 p
    · have hhalf0 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
      have hhalf1 : (2⁻¹ : ℝ≥0∞) < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
      exact (h_one_le β hb1).trans ((shannon_le_renyi_of_lt_one hhalf0 hhalf1 p).trans
        (renyi_le_hartley_of_lt_one hhalf0 hhalf1 p))
  rcases lt_trichotomy α 1 with ha1 | rfl | ha1
  · rcases lt_or_ge β 1 with hb1 | hb1
    · exact renyi_anti_lt_one ha0 hlt hb1 p
    · exact (h_one_le β hb1).trans (shannon_le_renyi_of_lt_one ha0 ha1 p)
  · rw [pmfRenyiEntropy_one]; exact h_one_le β hlt.le
  · have hatop : α ≠ ∞ := (hlt.trans_le le_top).ne
    by_cases hbtop : β = ∞
    · rw [hbtop, pmfRenyiEntropy_top]
      have ha_r : 1 < α.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hatop).mpr ha1
      simpa [ENNReal.ofReal_toReal hatop] using pmfMinEntropy_le_pmfRenyiEntropy_ofReal ha_r p
    · exact renyi_anti_one_lt ha1 hlt hbtop p
end SandwichAndAntotonicity
section EquivalenceAndProduct

variable {X Y : Type*}

private lemma map_equiv_apply (e : X ≃ Y) (p : PMF X) (y : Y) : p.map e y = p (e.symm y) := by
  classical
  exact (PMF.map_apply e p y).trans <| (tsum_eq_single (e.symm y) fun x hx ↦
    by simp [show y ≠ e x from fun hye ↦ hx (e.injective (by simpa using hye.symm))]).trans
      (by simp)

/-- Discrete Rényi entropy is invariant under pushforward along an equivalence $e : X \simeq Y$. -/
theorem pmfRenyiEntropy_map_equiv (e : X ≃ Y) (α : ℝ≥0∞) (p : PMF X) :
    pmfRenyiEntropy α (p.map e) = pmfRenyiEntropy α p := by
  by_cases h0 : α = 0
  · simp only [h0, pmfRenyiEntropy_zero, pmfHartleyEntropy_def, PMF.support_map,
      e.injective.encard_image]
  by_cases h1 : α = 1
  · simp only [h1, pmfRenyiEntropy_one, pmfShannonEntropy_def, map_equiv_apply]
    exact e.symm.tsum_eq fun x ↦ ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal)
  by_cases htop : α = ∞
  · simp only [htop, pmfRenyiEntropy_top, pmfMinEntropy_def, map_equiv_apply]
    rw [e.symm.iSup_comp]
  rw [pmfRenyiEntropy_of_ne h0 h1 htop, pmfRenyiEntropy_of_ne h0 h1 htop]
  simp_rw [map_equiv_apply]; rw [e.symm.tsum_eq fun x ↦ p x ^ α.toReal]

/-- Additivity of discrete Rényi entropy on independent products for all $\alpha$. -/
theorem pmfRenyiEntropy_prod (α : ℝ≥0∞) (p : PMF X) (q : PMF Y) :
    pmfRenyiEntropy α (p.prod q) = pmfRenyiEntropy α p + pmfRenyiEntropy α q := by
  by_cases h0 : α = 0
  · rw [h0, pmfRenyiEntropy_zero, pmfRenyiEntropy_zero, pmfRenyiEntropy_zero,
      pmfHartleyEntropy_def, pmfHartleyEntropy_def, pmfHartleyEntropy_def, PMF.support_prod,
      Set.encard_prod, ENat.toENNReal_mul, ENNReal.log_mul_add,
      EReal.toENNReal_add (ENNReal.zero_le_log_iff.mpr (one_le_support_encard_toENNReal p))
        (ENNReal.zero_le_log_iff.mpr (one_le_support_encard_toENNReal q))]
  by_cases h1 : α = 1
  · rw [h1, pmfRenyiEntropy_one, pmfRenyiEntropy_one, pmfRenyiEntropy_one]
    have hpoint : ∀ x y,
        ENNReal.ofReal (-((p.prod q) (x, y)).toReal * Real.log ((p.prod q) (x, y)).toReal) =
          q y * ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) +
            p x * ENNReal.ofReal (-(q y).toReal * Real.log (q y).toReal) := fun x y ↦ by
      rw [PMF.prod_apply, ENNReal.toReal_mul]
      let u : ℝ := (p x).toReal; let v : ℝ := (q y).toReal
      have hid : -(u * v) * Real.log (u * v) = v * (-u * Real.log u) + u * (-v * Real.log v) := by
        by_cases hu : u = 0
        · simp [hu]
        by_cases hv : v = 0
        · simp [hv]
        rw [Real.log_mul hu hv]; ring
      rw [show -((p x).toReal * (q y).toReal) * Real.log ((p x).toReal * (q y).toReal) =
          v * (-u * Real.log u) + u * (-v * Real.log v) from hid,
        ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (shannon_term_nonneg p x))
          (mul_nonneg ENNReal.toReal_nonneg (shannon_term_nonneg q y)),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (q.apply_ne_top y), ENNReal.ofReal_toReal (p.apply_ne_top x)]
    rw [pmfShannonEntropy_def, ENNReal.tsum_prod']
    simp_rw [hpoint, ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, q.tsum_coe,
      one_mul, ← pmfShannonEntropy_def]
    rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  by_cases htop : α = ∞
  · rw [htop, pmfRenyiEntropy_top, pmfRenyiEntropy_top, pmfRenyiEntropy_top]
    have hiSup : (⨆ z : X × Y, p.prod q z) = (⨆ x, p x) * (⨆ y, q y) := by
      rw [iSup_prod]; simp_rw [PMF.prod_apply, ← ENNReal.mul_iSup]; rw [← ENNReal.iSup_mul]
    have hMp := ENNReal.toReal_pos (iSup_apply_pos p).ne' (iSup_apply_ne_top p)
    have hMq := ENNReal.toReal_pos (iSup_apply_pos q).ne' (iSup_apply_ne_top q)
    rw [pmfMinEntropy_eq_ofReal, pmfMinEntropy_eq_ofReal, pmfMinEntropy_eq_ofReal, hiSup,
      ENNReal.toReal_mul, Real.log_mul hMp.ne' hMq.ne', neg_add,
      ENNReal.ofReal_add
        (neg_nonneg.mpr (Real.log_nonpos hMp.le
          (ENNReal.toReal_mono ENNReal.one_ne_top (iSup_apply_le_one p))))
        (neg_nonneg.mpr (Real.log_nonpos hMq.le
          (ENNReal.toReal_mono ENNReal.one_ne_top (iSup_apply_le_one q))))]
  have hr0 := ENNReal.toReal_pos h0 htop
  have hr1 : α.toReal ≠ 1 := fun heq ↦
    h1 (by rw [← ENNReal.ofReal_toReal htop, heq, ENNReal.ofReal_one])
  have htsum : ∑' z : X × Y, (p.prod q z) ^ α.toReal =
      (∑' x, p x ^ α.toReal) * (∑' y, q y ^ α.toReal) := by
    rw [ENNReal.tsum_prod']
    simp_rw [PMF.prod_apply, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_right]
  rcases lt_or_gt_of_ne hr1 with hr_lt | hr_gt
  · rw [pmfRenyiEntropy_of_ne h0 h1 htop, pmfRenyiEntropy_of_ne h0 h1 htop,
      pmfRenyiEntropy_of_ne h0 h1 htop, htsum, ENNReal.log_mul_add,
      EReal.left_distrib_of_nonneg
        (ENNReal.zero_le_log_iff.mpr (one_le_tsum_rpow_of_lt_one hr_lt p))
        (ENNReal.zero_le_log_iff.mpr (one_le_tsum_rpow_of_lt_one hr_lt q)),
      EReal.toENNReal_add (renyi_ereal_nonneg h1 htop p) (renyi_ereal_nonneg h1 htop q)]
  · have hα_gt : 1 < α := ENNReal.ofReal_toReal htop ▸ ENNReal.one_lt_ofReal.mpr hr_gt
    have hSp := ENNReal.toReal_pos (tsum_rpow_pos α.toReal p).ne'
      ((tsum_rpow_le_one_of_one_lt hr_gt p).trans_lt ENNReal.one_lt_top).ne
    have hSq := ENNReal.toReal_pos (tsum_rpow_pos α.toReal q).ne'
      ((tsum_rpow_le_one_of_one_lt hr_gt q).trans_lt ENNReal.one_lt_top).ne
    have hnp : (1 - α.toReal)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr hr_gt.le)
    rw [pmfRenyiEntropy_eq_ofReal_of_one_lt hα_gt htop,
      pmfRenyiEntropy_eq_ofReal_of_one_lt hα_gt htop,
      pmfRenyiEntropy_eq_ofReal_of_one_lt hα_gt htop, htsum, ENNReal.toReal_mul,
      Real.log_mul hSp.ne' hSq.ne', mul_add,
      ENNReal.ofReal_add
        (mul_nonneg_of_nonpos_of_nonpos hnp (Real.log_nonpos hSp.le
          (ENNReal.toReal_mono ENNReal.one_ne_top (tsum_rpow_le_one_of_one_lt hr_gt p))))
        (mul_nonneg_of_nonpos_of_nonpos hnp (Real.log_nonpos hSq.le
          (ENNReal.toReal_mono ENNReal.one_ne_top (tsum_rpow_le_one_of_one_lt hr_gt q))))]
end EquivalenceAndProduct
section FiniteUniformAndBinary

variable {X : Type*}

/-- Finite-alphabet uniform upper bound $H_\alpha(p) \le \log |X|$ for all $\alpha$. -/
theorem pmfRenyiEntropy_le_log_card [Fintype X] (α : ℝ≥0∞) (p : PMF X) :
    pmfRenyiEntropy α p ≤ ENNReal.ofReal (Real.log (Fintype.card X)) := by
  refine (pmfRenyiEntropy_anti p (zero_le : 0 ≤ α)).trans ?_; dsimp only
  have hne : Nonempty X := p.support_nonempty.nonempty
  have henc : p.support.encard ≤ (Fintype.card X : ℕ∞) :=
    (Set.encard_le_encard (Set.subset_univ _)).trans_eq (by simp [ENat.card_eq_coe_fintype_card])
  have hto : p.support.encard.toENNReal ≤ ENNReal.ofReal (Fintype.card X : ℝ) := by
    rw [ENNReal.ofReal_natCast]; exact mod_cast henc
  have hlog := ENNReal.log_monotone hto
  rw [ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr Fintype.card_pos)] at hlog
  rw [pmfRenyiEntropy_zero, pmfHartleyEntropy_def, ← EReal.real_coe_toENNReal]
  exact EReal.toENNReal_le_toENNReal hlog

/-- Any uniform distribution $p$ on finite $X$ satisfies $H_\alpha(p) = \log |X|$. -/
theorem pmfRenyiEntropy_of_apply_eq_inv_card [Fintype X] (α : ℝ≥0∞) {p : PMF X}
    (hp : ∀ x : X, p x = (Fintype.card X : ℝ≥0∞)⁻¹) :
    pmfRenyiEntropy α p = ENNReal.ofReal (Real.log (Fintype.card X)) := by
  have hne : Nonempty X := p.support_nonempty.nonempty
  have hmin : pmfMinEntropy p = ENNReal.ofReal (Real.log (Fintype.card X)) := by
    have hiSup : (⨆ x, p x) = (Fintype.card X : ℝ≥0∞)⁻¹ := by simp_rw [hp]; exact iSup_const
    rw [pmfMinEntropy_def, hiSup, ENNReal.log_inv, neg_neg, ← ENNReal.ofReal_natCast,
      ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr Fintype.card_pos), EReal.real_coe_toENNReal]
  have hle_min : pmfMinEntropy p ≤ pmfRenyiEntropy α p := by
    simpa using pmfRenyiEntropy_anti p (le_top : α ≤ ∞)
  exact le_antisymm (pmfRenyiEntropy_le_log_card α p) (hmin ▸ hle_min)

/-- Exact Rényi entropy $\log |X|$ of the uniform `PMF.ofFintype` on a finite nonempty type $X$. -/
theorem pmfRenyiEntropy_uniform_ofFintype [Fintype X] [Nonempty X] (α : ℝ≥0∞) :
    pmfRenyiEntropy α (PMF.ofFintype (Function.const X (Fintype.card X : ℝ≥0∞)⁻¹)
      (by dsimp only [Function.const]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)])) = ENNReal.ofReal (Real.log (Fintype.card X)) :=
  pmfRenyiEntropy_of_apply_eq_inv_card α fun x ↦ by simp [Function.const]

/-- Binary-entropy formula for discrete Shannon entropy on `Bool`. -/
theorem pmfShannonEntropy_bool (p : PMF Bool) :
    pmfShannonEntropy p = ENNReal.ofReal (Real.binEntropy (p true).toReal) := by
  have hsum : (p true).toReal + (p false).toReal = 1 := by
    simpa [Fintype.sum_bool] using p.sum_toReal_eq_one
  rw [pmfShannonEntropy_fintype, Fintype.sum_bool,
    show (p false).toReal = 1 - (p true).toReal by linarith,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp [Real.negMulLog]

/-- Binary-entropy specialization at order $\alpha = 1$ on `Bool`. -/
theorem pmfRenyiEntropy_one_bool (p : PMF Bool) :
    pmfRenyiEntropy 1 p = ENNReal.ofReal (Real.binEntropy (p true).toReal) := by
  rw [pmfRenyiEntropy_one, pmfShannonEntropy_bool]

/-- Positive witness on `Bool`: a distribution with $H_\alpha(p) = 0$ for all $\alpha$. -/
theorem exists_pmf_bool_pmfRenyiEntropy_eq_zero :
    ∃ p : PMF Bool, ∀ α : ℝ≥0∞, pmfRenyiEntropy α p = 0 :=
  ⟨PMF.pure true, fun α ↦ pmfRenyiEntropy_pure α true⟩

/-- Negative witness on `Bool`: a distribution with $H_\alpha(p) \ne 0$ for all $\alpha$. -/
theorem exists_pmf_bool_pmfRenyiEntropy_ne_zero :
    ∃ p : PMF Bool, ∀ α : ℝ≥0∞, pmfRenyiEntropy α p ≠ 0 := by
  refine ⟨PMF.ofFintype (Function.const Bool 2⁻¹)
    (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two), fun α ↦ ?_⟩
  rw [pmfRenyiEntropy_of_apply_eq_inv_card α fun b ↦ by simp [Function.const], Fintype.card_bool]
  exact (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))).ne'

/-- Nontrivial witness on $\mathrm{Fin}\, 3$ with $0 < H_\infty(p) < H_2(p) < H_0(p)$. -/
theorem exists_pmf_fin_three_strictAnti_orders :
    ∃ p : PMF (Fin 3), 0 < pmfRenyiEntropy ∞ p ∧
      pmfRenyiEntropy ∞ p < pmfRenyiEntropy 2 p ∧ pmfRenyiEntropy 2 p < pmfRenyiEntropy 0 p := by
  let w : Fin 3 → ℝ≥0∞ := fun i ↦ if i = 0 then 2⁻¹ else 4⁻¹
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]; dsimp [w]
    have h22 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
      rw [← ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]; norm_num
    rw [add_assoc, ← h22, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one,
      ENNReal.inv_two_add_inv_two]
  let p : PMF (Fin 3) := PMF.ofFintype w hw_sum
  have hiSup : (⨆ i : Fin 3, p i) = 2⁻¹ :=
    le_antisymm (iSup_le fun i ↦ by fin_cases i <;> simp [p, w] <;> norm_num)
      (le_iSup_of_le 0 (by simp [p, w]))
  have hmin : pmfRenyiEntropy ∞ p = ENNReal.ofReal (Real.log 2) := by
    rw [pmfRenyiEntropy_top, pmfMinEntropy_eq_ofReal, hiSup,
      show (2⁻¹ : ℝ≥0∞).toReal = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
  have h2 : pmfRenyiEntropy 2 p = ENNReal.ofReal (Real.log (8 / 3)) := by
    rw [pmfRenyiEntropy_fintype (by norm_num) (by norm_num) (by simp), Fin.sum_univ_three,
      show (p 0).toReal = 2⁻¹ by simp [p, w],
      show (p 1).toReal = 4⁻¹ by simp [p, w, show (1 : Fin 3) ≠ 0 by decide],
      show (p 2).toReal = 4⁻¹ by simp [p, w, show (2 : Fin 3) ≠ 0 by decide],
      show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    congr 1; norm_num; rw [← Real.log_inv]; norm_num
  have hsupp : p.support = Set.univ := by ext i; fin_cases i <;> simp [p, w]
  have h0_ent : pmfRenyiEntropy 0 p = ENNReal.ofReal (Real.log 3) := by
    rw [pmfRenyiEntropy_zero, pmfHartleyEntropy_def, hsupp, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe,
      ← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (by norm_num),
      EReal.real_coe_toENNReal]; norm_num
  have hlt_ofReal : ∀ {a b : ℝ}, 1 < a → a < b →
      ENNReal.ofReal (Real.log a) < ENNReal.ofReal (Real.log b) := fun {a b} ha hab ↦
    (ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (ha.trans hab))).mpr
      (Real.log_lt_log (zero_lt_one.trans ha) hab)
  exact ⟨p, hmin ▸ ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num)),
    hmin ▸ h2 ▸ hlt_ofReal (by norm_num) (by norm_num),
    h2 ▸ h0_ent ▸ hlt_ofReal (by norm_num) (by norm_num)⟩
end FiniteUniformAndBinary
end InformationTheory

end

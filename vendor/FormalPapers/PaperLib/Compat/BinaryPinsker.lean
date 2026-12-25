/-
Copyright (c) 2026 AI Safety Formalization Atlas contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Sequential.InformationBound

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Pinsker's inequality for two Bernoulli laws

`PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds` proves this for the measure-theoretic
divergence, through Tau Ceti's variational formula. The arXiv:2501.19105 files need only the real
inequality, which is proved here by calculus. This file was written for the port to Lean v4.33.0.
-/

public section

open Set

namespace InformationTheory

private lemma two_mul_sq_sub_le_aux {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) :
    2 * (p - q) ^ 2 ≤ binaryKLDiv p q := by
  let g : ℝ → ℝ := fun x ↦ -(p * Real.log x) - (1 - p) * Real.log (1 - x) - 2 * (p - x) ^ 2
  have hder : ∀ x ∈ Icc p q, HasDerivAt g ((x - p) * (1 - 2 * x) ^ 2 / (x * (1 - x))) x := by
    intro x hx
    have hx0 : 0 < x := hp.trans_le hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have h1 := ((Real.hasDerivAt_log hx0.ne').const_mul p).neg
    have h2 := (((hasDerivAt_id x).const_sub 1).log hx1.ne').const_mul (1 - p)
    have h3 := (((hasDerivAt_id x).const_sub p).pow 2).const_mul 2
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    have hx0' := hx0.ne'
    have hx1' := hx1.ne'
    simp only [id]
    field_simp
    ring
  have hmono : MonotoneOn g (Icc p q) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p q)
      (fun x hx ↦ (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hder x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ by
        have hx' := interior_subset hx
        have hx0 : 0 < x := hp.trans_le hx'.1
        have hx1 : 0 < 1 - x := by linarith [hx'.2]
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx'.1) (sq_nonneg _)) (mul_pos hx0 hx1).le
  have h := hmono (left_mem_Icc.mpr hpq) (right_mem_Icc.mpr hpq) hpq
  have hp1 : 0 < 1 - p := by linarith
  have hq0 : 0 < q := hp.trans_le hpq
  have hq1 : 0 < 1 - q := by linarith
  simp only [g] at h
  rw [binaryKLDiv_def, Real.log_div hp.ne' hq0.ne', Real.log_div hp1.ne' hq1.ne']
  linarith

/-- **Binary Pinsker's inequality**: `2 (p - q) ^ 2 ≤ binaryKLDiv p q` for `p ∈ [0, 1]` and
`q ∈ (0, 1)`. -/
theorem two_mul_sq_sub_le_binaryKLDiv {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q)
    (hq1 : q < 1) : 2 * (p - q) ^ 2 ≤ binaryKLDiv p q := by
  have hopen : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * (r - q) ^ 2 ≤ binaryKLDiv r q := by
    intro r hr
    rcases le_total r q with h | h
    · exact two_mul_sq_sub_le_aux hr.1 h hq1
    · have h' := two_mul_sq_sub_le_aux (p := 1 - r) (q := 1 - q) (by linarith [hr.2])
        (by linarith) (by linarith)
      rw [binaryKLDiv_def] at h' ⊢
      rw [sub_sub_cancel, sub_sub_cancel] at h'
      linarith [show (1 - r - (1 - q)) ^ 2 = (r - q) ^ 2 by ring]
  have hcont : Continuous fun r : ℝ ↦ binaryKLDiv r q := by
    have hlog : ∀ (r : ℝ) {s : ℝ}, s ≠ 0 →
        r * Real.log (r / s) = r * Real.log r - r * Real.log s := by
      intro r s hs
      rcases eq_or_ne r 0 with rfl | hr
      · simp
      · rw [Real.log_div hr hs, mul_sub]
    have heq : (fun r : ℝ ↦ binaryKLDiv r q) = fun r ↦ r * Real.log r - r * Real.log q +
        ((1 - r) * Real.log (1 - r) - (1 - r) * Real.log (1 - q)) := by
      ext r
      rw [binaryKLDiv_def, hlog r hq0.ne', hlog (1 - r) (sub_pos.mpr hq1).ne']
    rw [heq]
    have h1 := Real.continuous_mul_log
    have h2 : Continuous fun r : ℝ ↦ (1 - r) * Real.log (1 - r) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    fun_prop
  have hclosed : IsClosed {r : ℝ | 2 * (r - q) ^ 2 ≤ binaryKLDiv r q} :=
    isClosed_le (by fun_prop) hcont
  have hsub := closure_minimal (s := Ioo (0 : ℝ) 1) hopen hclosed
  rw [closure_Ioo zero_ne_one] at hsub
  exact hsub ⟨hp0, hp1⟩

end InformationTheory

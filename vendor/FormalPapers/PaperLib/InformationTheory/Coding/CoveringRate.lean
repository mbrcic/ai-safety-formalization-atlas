module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The `q`-ary entropy function in base `q`

Excerpt of PaperLib.InformationTheory.Coding.CoveringRate: only `Real.qaryEntropyBase` with its
basic properties. The covering-code theorems are left out, with the sphere-packing file they
import.
-/

@[expose] public section

open Filter Finset Function Set

open scoped Topology

namespace Real

private lemma qaryEntropy_eq_mul_log_add_binEntropy (q : ℕ) (p : ℝ) :
    qaryEntropy q p = p * log ((q : ℝ) - 1) + binEntropy p := by
  let g : ℝ → ℝ := fun x ↦ qaryEntropy q x - (x * log ((q : ℝ) - 1) + binEntropy x)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hd : ∀ x, x ≠ 0 → x ≠ 1 → HasDerivAt g 0 x := fun x hx0 hx1 ↦ by
    have h1 := (hasDerivAt_id x).mul_const (log ((q : ℝ) - 1))
    have h2 := (hasDerivAt_qaryEntropy (q := q) hx0 hx1).sub
      (h1.add (hasDerivAt_binEntropy hx0 hx1))
    have h3 : (log ((q : ℝ) - 1) + log (1 - x) - log x) -
        (1 * log ((q : ℝ) - 1) + (log (1 - x) - log x)) = 0 := by ring
    exact h3 ▸ h2
  have hc : ∀ {s : Set ℝ}, Convex ℝ s → (∀ x ∈ interior s, x ≠ 0 ∧ x ≠ 1) →
      ∀ {x y}, x ∈ s → y ∈ s → g x = g y := fun {s} hs hi {x y} hx hy ↦ by
    have hdiff : DifferentiableOn ℝ g (interior s) := fun z hz ↦
      (hd z (hi z hz).1 (hi z hz).2).differentiableAt.differentiableWithinAt
    have hm := monotoneOn_of_deriv_nonneg hs hg.continuousOn hdiff fun z hz ↦
      (hd z (hi z hz).1 (hi z hz).2).deriv.ge
    have ha := antitoneOn_of_deriv_nonpos hs hg.continuousOn hdiff fun z hz ↦
      (hd z (hi z hz).1 (hi z hz).2).deriv.le
    rcases le_total x y with h | h <;>
      [exact le_antisymm (hm hx hy h) (ha hx hy h); exact le_antisymm (ha hy hx h) (hm hy hx h)]
  suffices g p = 0 by dsimp [g] at this; linarith
  rcases le_or_gt p 0 with hp0 | hp0
  · exact (hc (convex_Iic 0) (fun x hx ↦ by rw [interior_Iic, Set.mem_Iio] at hx; exact ⟨hx.ne,
      (hx.trans zero_lt_one).ne⟩) (y := 0) hp0 (Set.mem_Iic.2 le_rfl)).trans
      (by simp [g])
  rcases le_or_gt p 1 with hp1 | hp1
  · exact (hc (convex_Icc 0 1) (fun x hx ↦ by rw [interior_Icc, Set.mem_Ioo] at hx; exact ⟨hx.1.ne',
      hx.2.ne⟩) ⟨hp0.le, hp1⟩ ⟨le_rfl, zero_le_one⟩).trans (by simp [g])
  · exact (hc (convex_Ici 1) (fun x hx ↦ by rw [interior_Ici, Set.mem_Ioi] at hx; exact
      ⟨(zero_lt_one.trans hx).ne', hx.ne'⟩) (y := 1) (Set.mem_Ici.2 hp1.le)
      (Set.mem_Ici.2 le_rfl)).trans (by simp [g])

private lemma log_natCast_pos_of_two_le {q : ℕ} (hq : 2 ≤ q) : 0 < log (q : ℝ) :=
  log_pos (by exact_mod_cast (by omega : 1 < q))

/-- Base-$q$ normalized $q$-ary entropy $H_q(x) = h_q(x) / \log q$. -/
noncomputable def qaryEntropyBase (q : ℕ) (x : ℝ) : ℝ := qaryEntropy q x / log q

theorem qaryEntropyBase_def (q : ℕ) (x : ℝ) : qaryEntropyBase q x = qaryEntropy q x / log q := rfl

@[simp] theorem qaryEntropyBase_zero (q : ℕ) : qaryEntropyBase q 0 = 0 := by
  simp [qaryEntropyBase_def]

@[simp] theorem qaryEntropyBase_one (q : ℕ) : qaryEntropyBase q 1 = log (q - 1 : ℤ) / log q := by
  simp [qaryEntropyBase_def]

/-- At `x = 1 - 1 / q`, `qaryEntropyBase q (1 - 1 / q) = 1` for every `2 ≤ q`. -/
theorem qaryEntropyBase_one_sub_inv {q : ℕ} (hq : 2 ≤ q) :
    qaryEntropyBase q (1 - 1 / (q : ℝ)) = 1 := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
  rw [qaryEntropyBase_def, qaryEntropy_eq_mul_log_add_binEntropy,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, show 1 - (1 - 1 / (q : ℝ)) = 1 / (q : ℝ) by ring]
  simp only [negMulLog_def]; rw [show 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / q by field_simp,
    log_div hq1.ne' hq0.ne', one_div, log_inv]
  field_simp [(log_natCast_pos_of_two_le hq).ne']; ring

/-- Concrete witness: `qaryEntropyBase 2 (1 / 2) = 1`. -/
theorem qaryEntropyBase_two_half : qaryEntropyBase 2 (1 / 2) = 1 := by
  have h := qaryEntropyBase_one_sub_inv (q := 2) (by decide); norm_num at h ⊢; exact h

/-- On `[0, 1]`, `qaryEntropyBase q x` is nonnegative. -/
theorem qaryEntropyBase_nonneg (q : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ qaryEntropyBase q x := div_nonneg (qaryEntropy_nonneg hx0 hx1) (log_natCast_nonneg q)

/-- On `(0, 1)`, `qaryEntropyBase q x` is strictly positive for `2 ≤ q`. -/
theorem qaryEntropyBase_pos {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < qaryEntropyBase q x := div_pos (qaryEntropy_pos hx0 hx1) (log_natCast_pos_of_two_le hq)

/-- For `2 ≤ q`, `qaryEntropyBase q` is strictly increasing on `[0, 1 - 1 / q]`. -/
theorem qaryEntropyBase_strictMonoOn {q : ℕ} (hq : 2 ≤ q) :
    StrictMonoOn (qaryEntropyBase q) (Icc 0 (1 - 1 / (q : ℝ))) := fun _ hx _ hy hxy ↦
  div_lt_div_of_pos_right (qaryEntropy_strictMonoOn hq hx hy hxy) (log_natCast_pos_of_two_le hq)

/-- For `2 ≤ q`, `qaryEntropyBase q` is strictly decreasing on `[1 - 1 / q, 1]`. -/
theorem qaryEntropyBase_strictAntiOn {q : ℕ} (hq : 2 ≤ q) :
    StrictAntiOn (qaryEntropyBase q) (Icc (1 - 1 / (q : ℝ)) 1) := fun _ hx _ hy hxy ↦
  div_lt_div_of_pos_right (qaryEntropy_strictAntiOn hq hx hy hxy) (log_natCast_pos_of_two_le hq)

/-- On `[0, 1]`, `qaryEntropyBase q x < 1` away from `1 - 1 / q`. -/
theorem qaryEntropyBase_lt_one {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hne : x ≠ 1 - 1 / (q : ℝ)) : qaryEntropyBase q x < 1 := by
  have hq_ge : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hinv_le : 1 / (q : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hinv_pos : 0 < 1 / (q : ℝ) := by positivity
  rw [← qaryEntropyBase_one_sub_inv hq]; rcases lt_or_gt_of_ne hne with hlt | hgt <;>
    [exact qaryEntropyBase_strictMonoOn hq ⟨hx0, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt;
     exact qaryEntropyBase_strictAntiOn hq ⟨le_rfl, by linarith⟩ ⟨hgt.le, hx1⟩ hgt]

end Real

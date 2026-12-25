module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijeet Mulgund, Chirag Pabbaraju,
   "Relating Misfit to Gain in Weak-to-Strong Generalization Beyond the Squared Loss",
   arXiv:2501.19105 (v2), https://arxiv.org/abs/2501.19105. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2501_19105.BregmanGeometry
public import Papers.arxiv_2501_19105.Defs
public import Papers.arxiv_2501_19105.MultiClassKL

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bregman Misfit-Gain Inequalities and Convex Classification Corollaries

This module formalizes the Bregman misfit-gain theory and convex classification corollaries for
`arXiv:2501.19105v2` (*Relating Misfit to Gain in Weak-to-Strong Generalization Beyond the
Squared Loss*, Mulgund and Pabbaraju):

- Sequential consistency (`IsSequentiallyConsistent`), its `ε-δ` characterization, and
  verification for multi-class negative Shannon entropy (`negEntropyGen_isSequentiallyConsistent`).
- An extended-real proper convex counterexample (`counterexPsiEReal`, `counterexPsi`,
  `bregman_misfit_gain_literal_counterexample`) showing that the literal statement of the Bregman
  Misfit-Gain Inequality without a boundary-steepness or interior-closure assumption fails when
  the forward projection lands on `frontier U`.
- Sharp repairs under boundary steepness (`bregman_misfit_gain_of_steep`) and under interior
  closure (`bregman_misfit_gain_of_closure_subset`), together with the exact-minimizer
  (`bregman_misfit_gain_of_isMin`) and squared-loss (`squaredLoss_misfit_gain`) specializations.
- The multi-class (`multiClass_misfit_gain_convex`) and binary (`crossEntropy_misfit_gain_convex`,
  `crossEntropy_misfit_gain_exact`, `existsUnique_crossEntropy_minimizer_of_isClosed`,
  `crossEntropy_misfit_gain_exact_of_isClosed`) cross-entropy misfit-gain inequalities under their
  exact hypotheses.

All results are proved under standard Lean axioms.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2501_19105

/-! ### 1. Sequential Consistency -/

section SequentialConsistency

/-- Sequential consistency of a Bregman divergence generator `ψ` on a domain `U`:
for any fixed `y ∈ U` and sequence `x_k ∈ U`, `D_ψ(x_k, y) → 0` implies `x_k → y`. -/
def IsSequentiallyConsistent {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ y ∈ U, ∀ x : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, x k ∈ U) →
    Tendsto (fun k ↦ bregmanDivergence ψ (x k) y) atTop (𝓝 0) → Tendsto x atTop (𝓝 y)

theorem isSequentiallyConsistent_def {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsSequentiallyConsistent ψ U =
      (∀ y ∈ U, ∀ x : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, x k ∈ U) →
        Tendsto (fun k ↦ bregmanDivergence ψ (x k) y) atTop (𝓝 0) → Tendsto x atTop (𝓝 y)) := by
  rfl

@[simp]
theorem isSequentiallyConsistent_iff {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsSequentiallyConsistent ψ U ↔
      ∀ y ∈ U, ∀ x : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, x k ∈ U) →
        Tendsto (fun k ↦ bregmanDivergence ψ (x k) y) atTop (𝓝 0) → Tendsto x atTop (𝓝 y) := by
  rfl

/-- `ε-δ` characterization of sequential consistency for a nonnegative Bregman divergence. -/
theorem isSequentiallyConsistent_iff_forall_exists_delta {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hnonneg : ∀ x ∈ U, ∀ y ∈ U, 0 ≤ bregmanDivergence ψ x y) :
    IsSequentiallyConsistent ψ U ↔
      ∀ y ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ U, bregmanDivergence ψ x y ≤ δ → ‖x - y‖ ≤ ε := by
  constructor
  · intro hseq y hy ε hε
    by_contra h
    push Not at h
    have hex : ∀ k : ℕ, ∃ x ∈ U,
        bregmanDivergence ψ x y ≤ (1 : ℝ) / ((k : ℝ) + 1) ∧ ε < ‖x - y‖ := fun k ↦
      h ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity)
    choose x hxU hxD hxnorm using hex
    have hD_lim : Tendsto (fun k : ℕ ↦ bregmanDivergence ψ (x k) y) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ hnonneg (x k) (hxU k) y hy) hxD
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hx_lim : Tendsto x atTop (𝓝 y) := hseq y hy x hxU hD_lim
    have hnorm_lim : Tendsto (fun k ↦ ‖x k - y‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hx_lim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_lim ε hε
    have hlt : ‖x N - y‖ < ε := by
      have hdist := hN N le_rfl
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hdist
    linarith [hxnorm N]
  · intro hδ y hy x hxU hlim
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_prop⟩ := hδ y hy (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim δ hδ_pos
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdk : bregmanDivergence ψ (x k) y ≤ δ := by
      have hdist := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg (x k) (hxU k) y hy)] at hdist
      exact hdist.le
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hδ_prop (x k) (hxU k) hdk) (half_lt_self hε)

/-- Negative Shannon entropy on the open reduced simplex is sequentially consistent. -/
theorem negEntropyGen_isSequentiallyConsistent (m : ℕ) :
    IsSequentiallyConsistent (negEntropyGen (m := m)) (interior (TauCeti.fullSimplex m)) :=
  fun _ hy _ hx hlim ↦ tendsto_of_bregmanDivergence_negEntropyGen_tendsto_zero hy hx hlim

end SequentialConsistency

/-! ### 2. Counterexample to the Literal Statement without Boundary Conditions -/

section LiteralCounterexample

/-- Open upper half-plane $U = \{p \in \mathbb{R}^2 : p_1 > 0\}$ used in the counterexample. -/
def counterexDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 1}

theorem counterexDomain_def :
    counterexDomain = {p : EuclideanSpace ℝ (Fin 2) | 0 < p 1} := by rfl

@[simp]
theorem mem_counterexDomain_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ counterexDomain ↔ 0 < p 1 := by rfl

/-- Generator $\psi(x, y) = x^2 / y + x^2 + y^2$ on $y > 0$ (extended by $0$ elsewhere). -/
noncomputable def counterexPsi (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < p 1 then (p 0) ^ 2 / p 1 + (p 0) ^ 2 + (p 1) ^ 2 else 0

theorem counterexPsi_def (p : EuclideanSpace ℝ (Fin 2)) :
    counterexPsi p = if 0 < p 1 then (p 0) ^ 2 / p 1 + (p 0) ^ 2 + (p 1) ^ 2 else 0 := by rfl

theorem counterexPsi_of_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ counterexDomain) :
    counterexPsi p = (p 0) ^ 2 / p 1 + (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [counterexPsi_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hp h

theorem isOpen_counterexDomain : IsOpen counterexDomain :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

theorem nonempty_counterexDomain : counterexDomain.Nonempty :=
  ⟨WithLp.toLp 2 ![0, 1], by simp⟩

theorem convex_counterexDomain : Convex ℝ counterexDomain := by
  intro p hp q hq a b ha hb hab
  rw [mem_counterexDomain_iff] at hp hq ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, zero_add, one_mul]
    exact hq
  · nlinarith

/-- The counterexample generator is strictly convex on `counterexDomain`. -/
theorem strictConvexOn_counterexPsi : StrictConvexOn ℝ counterexDomain counterexPsi := by
  refine ⟨convex_counterexDomain, fun p hp q hq hpq a b ha hb hab ↦ ?_⟩
  have hcomb : a • p + b • q ∈ counterexDomain :=
    convex_counterexDomain hp hq ha.le hb.le hab
  rw [counterexPsi_of_mem hcomb, counterexPsi_of_mem hp, counterexPsi_of_mem hq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hp1 : 0 < p 1 := hp
  have hq1 : 0 < q 1 := hq
  have hden : 0 < a * p 1 + b * q 1 := by nlinarith
  have hfrac : (a * p 0 + b * q 0) ^ 2 / (a * p 1 + b * q 1) ≤
      a * ((p 0) ^ 2 / p 1) + b * ((q 0) ^ 2 / q 1) := by
    rw [div_le_iff₀ hden]
    have hprod : 0 < p 1 * q 1 := mul_pos hp1 hq1
    have hdiff : (a * ((p 0) ^ 2 / p 1) + b * ((q 0) ^ 2 / q 1)) * (a * p 1 + b * q 1) -
        (a * p 0 + b * q 0) ^ 2 =
        a * b * (p 0 * q 1 - q 0 * p 1) ^ 2 / (p 1 * q 1) := by
      field_simp [hp1.ne', hq1.ne']
      ring
    have hnn : 0 ≤ a * b * (p 0 * q 1 - q 0 * p 1) ^ 2 / (p 1 * q 1) := by positivity
    linarith
  have hne_sq : 0 < (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : p 0 = q 0 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
    have h1 : p 1 = q 1 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hquad : (a * p 0 + b * q 0) ^ 2 + (a * p 1 + b * q 1) ^ 2 <
      a * ((p 0) ^ 2 + (p 1) ^ 2) + b * ((q 0) ^ 2 + (q 1) ^ 2) := by
    have hid : a * ((p 0) ^ 2 + (p 1) ^ 2) + b * ((q 0) ^ 2 + (q 1) ^ 2) -
        ((a * p 0 + b * q 0) ^ 2 + (a * p 1 + b * q 1) ^ 2) =
        a * b * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
      have ha2 : a = 1 - b := by linarith
      rw [ha2]
      ring
    have hpos : 0 < a * b * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) :=
      mul_pos (mul_pos ha hb) hne_sq
    linarith
  linarith

/-- Extended-real proper convex extension $\psi : \mathbb{R}^2 \to \mathbb{R} \cup \{\infty\}$
of `counterexPsi`, equal to `x^2 / y + x^2 + y^2` for `y > 0`, `0` at `(0, 0)`, and `⊤`
elsewhere (`arxiv/main-result.tex:7-26`, `arxiv/preliminaries.tex:26`). -/
noncomputable def counterexPsiEReal (p : EuclideanSpace ℝ (Fin 2)) : EReal :=
  if 0 < p 1 then (((p 0) ^ 2 / p 1 + (p 0) ^ 2 + (p 1) ^ 2 : ℝ) : EReal)
  else if p 1 = 0 ∧ p 0 = 0 then (0 : EReal)
  else ⊤

theorem counterexPsiEReal_def (p : EuclideanSpace ℝ (Fin 2)) :
    counterexPsiEReal p =
      if 0 < p 1 then (((p 0) ^ 2 / p 1 + (p 0) ^ 2 + (p 1) ^ 2 : ℝ) : EReal)
      else if p 1 = 0 ∧ p 0 = 0 then (0 : EReal)
      else ⊤ := by rfl

theorem counterexPsiEReal_of_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ counterexDomain) :
    counterexPsiEReal p = ((counterexPsi p : ℝ) : EReal) := by
  rw [counterexPsiEReal_def, counterexPsi_of_mem hp]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hp h

theorem counterexPsiEReal_toReal_of_mem {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ counterexDomain) :
    (counterexPsiEReal p).toReal = counterexPsi p := by
  rw [counterexPsiEReal_of_mem hp, EReal.toReal_coe]

theorem counterexPsiEReal_nonneg (p : EuclideanSpace ℝ (Fin 2)) :
    (0 : EReal) ≤ counterexPsiEReal p := by
  rw [counterexPsiEReal_def]
  split_ifs with h1 h2
  · exact EReal.coe_nonneg.mpr (by positivity)
  · exact le_rfl
  · exact le_top

theorem counterexPsiEReal_ne_bot (p : EuclideanSpace ℝ (Fin 2)) :
    counterexPsiEReal p ≠ ⊥ := by
  intro hbot
  have h := counterexPsiEReal_nonneg p
  rw [hbot] at h
  exact not_le_of_gt (by simp : (⊥ : EReal) < 0) h

theorem interior_dom_counterexPsiEReal :
    interior {p : EuclideanSpace ℝ (Fin 2) | counterexPsiEReal p < ⊤} = counterexDomain := by
  apply Set.Subset.antisymm
  · intro p hp
    have hlt : counterexPsiEReal p < ⊤ :=
      interior_subset (s := {p | counterexPsiEReal p < ⊤}) hp
    by_contra hp_not
    have hp1_le : p 1 ≤ 0 := not_lt.mp hp_not
    have hp0 : p 1 = 0 ∧ p 0 = 0 := by
      rw [counterexPsiEReal_def] at hlt
      split_ifs at hlt with h1 h2
      · exact absurd h1 hp_not
      · exact h2
      · exact absurd hlt (lt_irrefl ⊤)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -(ε / 2)]
    have hqp : dist q p < ε := by
      rw [dist_eq_norm]
      have hsq : ‖q - p‖ ^ 2 = (ε / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [q, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hp0.1, hp0.2, sub_zero]
        ring
      have hnorm : ‖q - p‖ = ε / 2 := by
        rw [← Real.sqrt_sq (norm_nonneg (q - p)), hsq, Real.sqrt_sq (by positivity)]
      linarith
    have hq_dom : counterexPsiEReal q < ⊤ :=
      interior_subset (s := {p | counterexPsiEReal p < ⊤}) (hball hqp)
    have hq1 : ¬ (0 : ℝ) < q 1 := by
      simp only [q, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
    have hq0 : ¬ (q 1 = 0 ∧ q 0 = 0) := by
      intro ⟨h, _⟩
      simp only [q, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      linarith
    rw [counterexPsiEReal_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hq1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hq0)] at hq_dom
    exact (lt_self_iff_false (⊤ : EReal)).mp hq_dom
  · refine interior_maximal (fun p hp ↦ ?_) isOpen_counterexDomain
    change counterexPsiEReal p < ⊤
    rw [counterexPsiEReal_of_mem hp]
    exact EReal.coe_lt_top _

/-- Global `EReal` Jensen convexity inequality for `counterexPsiEReal` on all of `ℝ²`. -/
theorem convex_counterexPsiEReal (p q : EuclideanSpace ℝ (Fin 2)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    counterexPsiEReal (a • p + b • q) ≤
      (a : EReal) * counterexPsiEReal p + (b : EReal) * counterexPsiEReal q := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  by_cases hp_top : counterexPsiEReal p = ⊤
  · have hrhs1 : (a : EReal) * counterexPsiEReal p = ⊤ := by
      rw [hp_top]
      exact EReal.coe_mul_top_of_pos ha_pos
    have hnn2 : (0 : EReal) ≤ (b : EReal) * counterexPsiEReal q :=
      mul_nonneg (EReal.coe_nonneg.mpr hb) (counterexPsiEReal_nonneg q)
    have hne_bot : (b : EReal) * counterexPsiEReal q ≠ ⊥ := by
      intro hbot
      rw [hbot] at hnn2
      exact not_le_of_gt (by simp : (⊥ : EReal) < 0) hnn2
    rw [hrhs1, EReal.top_add_of_ne_bot hne_bot]
    exact le_top
  by_cases hq_top : counterexPsiEReal q = ⊤
  · have hrhs2 : (b : EReal) * counterexPsiEReal q = ⊤ := by
      rw [hq_top]
      exact EReal.coe_mul_top_of_pos hb_pos
    have hnn1 : (0 : EReal) ≤ (a : EReal) * counterexPsiEReal p :=
      mul_nonneg (EReal.coe_nonneg.mpr ha) (counterexPsiEReal_nonneg p)
    have hne_bot : (a : EReal) * counterexPsiEReal p ≠ ⊥ := by
      intro hbot
      rw [hbot] at hnn1
      exact not_le_of_gt (by simp : (⊥ : EReal) < 0) hnn1
    rw [hrhs2, EReal.add_top_of_ne_bot hne_bot]
    exact le_top
  have hp_cases : 0 < p 1 ∨ (p 1 = 0 ∧ p 0 = 0) := by
    by_contra hnot
    push Not at hnot
    apply hp_top
    rw [counterexPsiEReal_def]
    split_ifs with h1 h2
    · linarith
    · exact absurd h2 (fun ⟨a, b⟩ ↦ hnot.2 a b)
    · rfl
  have hq_cases : 0 < q 1 ∨ (q 1 = 0 ∧ q 0 = 0) := by
    by_contra hnot
    push Not at hnot
    apply hq_top
    rw [counterexPsiEReal_def]
    split_ifs with h1 h2
    · linarith
    · exact absurd h2 (fun ⟨a, b⟩ ↦ hnot.2 a b)
    · rfl
  rcases hp_cases with hp1 | ⟨hp1z, hp0z⟩ <;> rcases hq_cases with hq1 | ⟨hq1z, hq0z⟩
  · have hcomb : a • p + b • q ∈ counterexDomain :=
      convex_counterexDomain hp1 hq1 ha hb hab
    rw [counterexPsiEReal_of_mem hcomb, counterexPsiEReal_of_mem hp1,
      counterexPsiEReal_of_mem hq1]
    have hle := strictConvexOn_counterexPsi.convexOn.2 hp1 hq1 ha hb hab
    simp only [smul_eq_mul] at hle
    norm_cast
  · have hcomb1 : 0 < (a • p + b • q) 1 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq1z, mul_zero, add_zero]
      exact mul_pos ha_pos hp1
    have hp_val : counterexPsiEReal p = ((counterexPsi p : ℝ) : EReal) :=
      counterexPsiEReal_of_mem hp1
    have hq_val : counterexPsiEReal q = (0 : EReal) := by
      rw [counterexPsiEReal_def]
      split_ifs with h1 h2
      · linarith
      · rfl
      · exact absurd ⟨hq1z, hq0z⟩ h2
    rw [counterexPsiEReal_of_mem hcomb1, hp_val, hq_val, mul_zero, add_zero, ← EReal.coe_mul,
      EReal.coe_le_coe_iff, counterexPsi_of_mem hcomb1, counterexPsi_of_mem hp1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq0z, hq1z, mul_zero, add_zero]
    have ha_le1 : a ≤ 1 := by linarith
    have ha2_le : a ^ 2 ≤ a := by nlinarith
    have hfrac : (a * p 0) ^ 2 / (a * p 1) = a * ((p 0) ^ 2 / p 1) := by
      field_simp [ha_pos.ne', hp1.ne']
    have hquad_nn : 0 ≤ (p 0) ^ 2 + (p 1) ^ 2 := by positivity
    calc (a * p 0) ^ 2 / (a * p 1) + (a * p 0) ^ 2 + (a * p 1) ^ 2
        = a * ((p 0) ^ 2 / p 1) + a ^ 2 * ((p 0) ^ 2 + (p 1) ^ 2) := by rw [hfrac]; ring
      _ ≤ a * ((p 0) ^ 2 / p 1) + a * ((p 0) ^ 2 + (p 1) ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right ha2_le hquad_nn)
      _ = a * ((p 0) ^ 2 / p 1 + (p 0) ^ 2 + (p 1) ^ 2) := by ring
  · have hcomb1 : 0 < (a • p + b • q) 1 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp1z, mul_zero, zero_add]
      exact mul_pos hb_pos hq1
    have hp_val : counterexPsiEReal p = (0 : EReal) := by
      rw [counterexPsiEReal_def]
      split_ifs with h1 h2
      · linarith
      · rfl
      · exact absurd ⟨hp1z, hp0z⟩ h2
    have hq_val : counterexPsiEReal q = ((counterexPsi q : ℝ) : EReal) :=
      counterexPsiEReal_of_mem hq1
    rw [counterexPsiEReal_of_mem hcomb1, hp_val, hq_val, mul_zero, zero_add, ← EReal.coe_mul,
      EReal.coe_le_coe_iff, counterexPsi_of_mem hcomb1, counterexPsi_of_mem hq1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp0z, hp1z, mul_zero, zero_add]
    have hb_le1 : b ≤ 1 := by linarith
    have hb2_le : b ^ 2 ≤ b := by nlinarith
    have hfrac : (b * q 0) ^ 2 / (b * q 1) = b * ((q 0) ^ 2 / q 1) := by
      field_simp [hb_pos.ne', hq1.ne']
    have hquad_nn : 0 ≤ (q 0) ^ 2 + (q 1) ^ 2 := by positivity
    calc (b * q 0) ^ 2 / (b * q 1) + (b * q 0) ^ 2 + (b * q 1) ^ 2
        = b * ((q 0) ^ 2 / q 1) + b ^ 2 * ((q 0) ^ 2 + (q 1) ^ 2) := by rw [hfrac]; ring
      _ ≤ b * ((q 0) ^ 2 / q 1) + b * ((q 0) ^ 2 + (q 1) ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hb2_le hquad_nn)
      _ = b * ((q 0) ^ 2 / q 1 + (q 0) ^ 2 + (q 1) ^ 2) := by ring
  · have hcomb0 : (a • p + b • q) 0 = 0 := by
      simp [hp0z, hq0z]
    have hcomb1 : (a • p + b • q) 1 = 0 := by
      simp [hp1z, hq1z]
    have hp_val : counterexPsiEReal p = (0 : EReal) := by
      rw [counterexPsiEReal_def]
      split_ifs with h1 h2
      · linarith
      · rfl
      · exact absurd ⟨hp1z, hp0z⟩ h2
    have hq_val : counterexPsiEReal q = (0 : EReal) := by
      rw [counterexPsiEReal_def]
      split_ifs with h1 h2
      · linarith
      · rfl
      · exact absurd ⟨hq1z, hq0z⟩ h2
    have hcomb_val : counterexPsiEReal (a • p + b • q) = (0 : EReal) := by
      rw [counterexPsiEReal_def]
      split_ifs with h1 h2
      · linarith
      · rfl
      · exact absurd ⟨hcomb1, hcomb0⟩ h2
    rw [hcomb_val, hp_val, hq_val, mul_zero, mul_zero, add_zero]

/-- Epigraph convexity of `counterexPsiEReal` over `ℝ² × ℝ`. -/
theorem convex_epigraph_counterexPsiEReal :
    Convex ℝ {pq : EuclideanSpace ℝ (Fin 2) × ℝ | counterexPsiEReal pq.1 ≤ (pq.2 : EReal)} := by
  intro x hx y hy a b ha hb hab
  change counterexPsiEReal (a • x.1 + b • y.1) ≤ ((a * x.2 + b * y.2 : ℝ) : EReal)
  have hx' : counterexPsiEReal x.1 ≤ (x.2 : EReal) := hx
  have hy' : counterexPsiEReal y.1 ≤ (y.2 : EReal) := hy
  have h1 : (a : EReal) * counterexPsiEReal x.1 ≤ (a : EReal) * (x.2 : EReal) :=
    mul_le_mul_of_nonneg_left hx' (EReal.coe_nonneg.mpr ha)
  have h2 : (b : EReal) * counterexPsiEReal y.1 ≤ (b : EReal) * (y.2 : EReal) :=
    mul_le_mul_of_nonneg_left hy' (EReal.coe_nonneg.mpr hb)
  have hj := convex_counterexPsiEReal x.1 y.1 ha hb hab
  have hadd : (a : EReal) * (x.2 : EReal) + (b : EReal) * (y.2 : EReal) =
      ((a * x.2 + b * y.2 : ℝ) : EReal) := by
    norm_cast
  exact hj.trans ((add_le_add h1 h2).trans_eq hadd)

/-- The counterexample generator is `C^1` on `counterexDomain`. -/
theorem contDiffOn_counterexPsi : ContDiffOn ℝ 1 counterexPsi counterexDomain := by
  have h0 : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) counterexDomain :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have h1 : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) counterexDomain :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hsmooth : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0) ^ 2 / p 1 + (p 0) ^ 2 + (p 1) ^ 2)
      counterexDomain :=
    (((h0.pow 2).div h1 fun p hp ↦ hp.ne').add (h0.pow 2)).add (h1.pow 2)
  exact hsmooth.congr fun p hp ↦ counterexPsi_of_mem hp

private lemma hasGradientAt_counterexPsi {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ counterexDomain) :
    HasGradientAt counterexPsi
      (WithLp.toLp 2 ![2 * q 0 / q 1 + 2 * q 0, -((q 0) ^ 2 / (q 1) ^ 2) + 2 * q 1]) q := by
  have hq1 : 0 < q 1 := hq
  let ψ₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ (p 0 * p 0) * (p 1)⁻¹ + p 0 * p 0 + p 1 * p 1
  have hp0 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hp0_sq := hp0.fun_mul hp0
  have hp1_sq := hp1.fun_mul hp1
  have hinv := (hasDerivAt_inv hq1.ne').comp_hasFDerivAt q hp1
  have hquot := hp0_sq.fun_mul hinv
  have htot := (hquot.fun_add hp0_sq).fun_add hp1_sq
  have hev : counterexPsi =ᶠ[𝓝 q] ψ₀ :=
    Filter.eventually_of_mem (isOpen_counterexDomain.mem_nhds hq) fun p hp ↦ by
      rw [counterexPsi_of_mem hp]
      simp only [ψ₀, sq, div_eq_mul_inv]
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (htot.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v
  have hproj0 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) v = v 0 := rfl
  have hproj1 : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) v = v 1 := rfl
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, add_apply, smul_apply, hproj0, hproj1, smul_eq_mul,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hq1.ne']
  ring

/-- Closed-form Bregman divergence of `counterexPsi` on `counterexDomain`. -/
theorem bregmanDivergence_counterexPsi_eq {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ counterexDomain) (hq : q ∈ counterexDomain) :
    bregmanDivergence counterexPsi p q =
      (q 1 * p 0 - q 0 * p 1) ^ 2 / ((q 1) ^ 2 * p 1) + ‖p - q‖ ^ 2 := by
  have hp1 : 0 < p 1 := hp
  have hq1 : 0 < q 1 := hq
  have hgrad := hasGradientAt_counterexPsi hq
  have hfd := hasGradientAt_iff_hasFDerivAt.mp hgrad
  rw [hfd.bregmanDivergence_eq p, counterexPsi_of_mem hp, counterexPsi_of_mem hq,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hp1.ne', hq1.ne']
  ring

/-- `counterexPsi` satisfies the strong quadratic lower bound `‖p - q‖^2 ≤ D_ψ(p, q)` on
`counterexDomain`. -/
theorem norm_sq_le_bregmanDivergence_counterexPsi {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ counterexDomain) (hq : q ∈ counterexDomain) :
    ‖p - q‖ ^ 2 ≤ bregmanDivergence counterexPsi p q := by
  rw [bregmanDivergence_counterexPsi_eq hp hq]
  have hp1 : 0 < p 1 := hp
  have hq1 : 0 < q 1 := hq
  have hnn : 0 ≤ (q 1 * p 0 - q 0 * p 1) ^ 2 / ((q 1) ^ 2 * p 1) := by positivity
  linarith

/-- `counterexPsi` is sequentially consistent on `counterexDomain`. -/
theorem counterexPsi_isSequentiallyConsistent :
    IsSequentiallyConsistent counterexPsi counterexDomain := by
  intro y hy x hx hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun k ↦ ‖x k - y‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ sq_nonneg _)
      (fun k ↦ norm_sq_le_bregmanDivergence_counterexPsi (hx k) hy) hlim
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖x k - y‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Case-1 counterexample to the literal statement of the Bregman Misfit-Gain Inequality
without a boundary-steepness or interior-closure hypothesis: all literal hypotheses hold on
`X = Unit`, `P = PMF.pure ()`, with proper nonnegative globally convex
`counterexPsiEReal : ℝ² → EReal` having `U = int(dom) = {p ∈ ℝ² | 0 < p 1}` and finite restriction
`counterexPsi`, yet for `ε = 1` and every `δ > 0` there exists `f_s ∈ F` within `δ` of the infimum
that violates the misfit-gain inequality. -/
theorem bregman_misfit_gain_literal_counterexample :
    ∃ (h_s : Unit → EuclideanSpace ℝ (Fin 1)) (h_w : Unit → EuclideanSpace ℝ (Fin 1))
      (f_w : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (g : Unit → EuclideanSpace ℝ (Fin 2))
      (F : Set (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))),
      (∀ x : Unit, PMF.pure () x ≠ 0) ∧
      (∀ p, (0 : EReal) ≤ counterexPsiEReal p) ∧
      (∀ p, counterexPsiEReal p ≠ ⊥) ∧
      Convex ℝ {pq : EuclideanSpace ℝ (Fin 2) × ℝ | counterexPsiEReal pq.1 ≤ (pq.2 : EReal)} ∧
      interior {p : EuclideanSpace ℝ (Fin 2) | counterexPsiEReal p < ⊤} = counterexDomain ∧
      (∀ p ∈ counterexDomain, (counterexPsiEReal p).toReal = counterexPsi p) ∧
      IsOpen counterexDomain ∧
      counterexDomain.Nonempty ∧
      Convex ℝ counterexDomain ∧
      StrictConvexOn ℝ counterexDomain counterexPsi ∧
      ContDiffOn ℝ 1 counterexPsi counterexDomain ∧
      IsSequentiallyConsistent counterexPsi counterexDomain ∧
      Convex ℝ F ∧
      (∀ f ∈ F, ∀ v, f v ∈ counterexDomain) ∧
      (∃ f_star ∈ F, g = f_star ∘ h_s) ∧
      (∀ v, f_w v ∈ counterexDomain) ∧
      (∀ x, g x ∈ counterexDomain) ∧
      ∀ δ > 0, ∃ f_s ∈ F,
        expBregman (PMF.pure ()) counterexPsi (f_s ∘ h_s) (f_w ∘ h_w) ≤
          sInf {r : ℝ | ∃ f ∈ F,
            r = expBregman (PMF.pure ()) counterexPsi (f ∘ h_s) (f_w ∘ h_w)} + δ ∧
        expBregman (PMF.pure ()) counterexPsi g (f_w ∘ h_w) -
          expBregman (PMF.pure ()) counterexPsi (f_s ∘ h_s) (f_w ∘ h_w) + 1 <
          expBregman (PMF.pure ()) counterexPsi g (f_s ∘ h_s) := by
  let h_s : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let h_w : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let g₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let f_w : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ q₀
  let g : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ g₀
  let W : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ≤ 0 ∧ 0 < p 1}
  let F : Set (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2)) :=
    {f | (∀ v, f v ∈ counterexDomain) ∧ f 0 ∈ W}
  have hq₀U : q₀ ∈ counterexDomain := by simp [q₀]
  have hg₀U : g₀ ∈ counterexDomain := by simp [g₀]
  have hg₀W : g₀ ∈ W := by simp [W, g₀]
  have hF_conv : Convex ℝ F := by
    intro f₁ hf₁ f₂ hf₂ a b ha hb hab
    refine ⟨fun v ↦ convex_counterexDomain (hf₁.1 v) (hf₂.1 v) ha hb hab, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hf₁.2.1, hf₂.2.1]
    · exact convex_counterexDomain (hf₁.1 0) (hf₂.1 0) ha hb hab
  have hreal : ∃ f_star ∈ F, g = f_star ∘ h_s :=
    ⟨fun _ ↦ g₀, ⟨fun _ ↦ hg₀U, hg₀W⟩, by ext x i; rfl⟩
  have hexp_pure : ∀ u v : Unit → EuclideanSpace ℝ (Fin 2),
      expBregman (PMF.pure ()) counterexPsi u v =
        bregmanDivergence counterexPsi (u ()) (v ()) := fun u v ↦ by
    simp [expBregman_apply, expPMF_def]
  have hD_expand : ∀ p ∈ counterexDomain,
      bregmanDivergence counterexPsi p q₀ =
        (p 0) ^ 2 / p 1 + (p 0) ^ 2 + (p 1) ^ 2 - 8 * p 0 + 2 * p 1 + 5 := fun p hp ↦ by
    rw [bregmanDivergence_counterexPsi_eq hp hq₀U, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hp1 : 0 < p 1 := hp
    simp only [q₀, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hp1.ne']
    ring
  have hfive_le_inf :
      (5 : ℝ) ≤ sInf {r : ℝ | ∃ f ∈ F,
        r = expBregman (PMF.pure ()) counterexPsi (f ∘ h_s) (f_w ∘ h_w)} := by
    refine le_csInf ?_ ?_
    · exact ⟨expBregman (PMF.pure ()) counterexPsi ((fun _ ↦ g₀) ∘ h_s) (f_w ∘ h_w),
        fun _ ↦ g₀, ⟨fun _ ↦ hg₀U, hg₀W⟩, rfl⟩
    · rintro r ⟨f, hf, rfl⟩
      rw [hexp_pure]
      change 5 ≤ bregmanDivergence counterexPsi (f 0) q₀
      rw [hD_expand (f 0) (hf.1 0)]
      have h1 : 0 < f 0 1 := hf.2.2
      have h0 : f 0 0 ≤ 0 := hf.2.1
      have hfrac : 0 ≤ (f 0 0) ^ 2 / f 0 1 := by positivity
      nlinarith [sq_nonneg (f 0 0), sq_nonneg (f 0 1)]
  have hD_g_fw : bregmanDivergence counterexPsi g₀ q₀ = 8 := by
    rw [hD_expand g₀ hg₀U]
    simp [g₀]
    norm_num
  refine ⟨h_s, h_w, f_w, g, F, fun _ ↦ by simp, counterexPsiEReal_nonneg,
    counterexPsiEReal_ne_bot, convex_epigraph_counterexPsiEReal, interior_dom_counterexPsiEReal,
    fun _ ↦ counterexPsiEReal_toReal_of_mem, isOpen_counterexDomain, nonempty_counterexDomain,
    convex_counterexDomain, strictConvexOn_counterexPsi, contDiffOn_counterexPsi,
    counterexPsi_isSequentiallyConsistent, hF_conv, fun _ hf ↦ hf.1, hreal,
    fun _ ↦ hq₀U, fun _ ↦ hg₀U, ?_⟩
  intro δ hδ
  let t : ℝ := min (1 / 4) (δ / 13)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_quarter : t ≤ 1 / 4 := min_le_left _ _
  have ht_le_delta : t ≤ δ / 13 := min_le_right _ _
  let p_t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(t ^ 2), t ^ 3]
  have hp_tU : p_t ∈ counterexDomain := by
    rw [mem_counterexDomain_iff]
    simp only [p_t, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    positivity
  have hp_tW : p_t ∈ W := by
    refine ⟨?_, hp_tU⟩
    simp only [p_t, Matrix.cons_val_zero]
    nlinarith [sq_nonneg t]
  let f_s : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ p_t
  have hf_sF : f_s ∈ F := ⟨fun _ ↦ hp_tU, hp_tW⟩
  have hD_fs_fw : bregmanDivergence counterexPsi p_t q₀ =
      t + t ^ 4 + t ^ 6 + 8 * t ^ 2 + 2 * t ^ 3 + 5 := by
    rw [hD_expand p_t hp_tU]
    simp only [p_t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [ht_pos.ne']
    ring
  have hD_fs_fw_le : bregmanDivergence counterexPsi p_t q₀ ≤ 5 + δ := by
    rw [hD_fs_fw]
    have ht1 : t ≤ 1 := by linarith
    have ht2 : t ^ 2 ≤ t := by nlinarith
    have ht3 : t ^ 3 ≤ t := by nlinarith
    have ht4 : t ^ 4 ≤ t := by nlinarith
    have ht6 : t ^ 6 ≤ t := by nlinarith
    linarith
  have hD_fs_fw_ge : 5 ≤ bregmanDivergence counterexPsi p_t q₀ := by
    rw [hD_fs_fw]
    have h1 : 0 ≤ t ^ 4 := by positivity
    have h2 : 0 ≤ t ^ 6 := by positivity
    have h3 : 0 ≤ t ^ 2 := by positivity
    have h4 : 0 ≤ t ^ 3 := by positivity
    linarith
  have hD_g_fs : bregmanDivergence counterexPsi g₀ p_t =
      1 / t ^ 2 + t ^ 4 + (1 - t ^ 3) ^ 2 := by
    rw [bregmanDivergence_counterexPsi_eq hg₀U hp_tU, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [g₀, p_t, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [ht_pos.ne']
    ring
  have h16_le : (16 : ℝ) ≤ 1 / t ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos ht_pos)]
    nlinarith
  refine ⟨f_s, hf_sF, ?_, ?_⟩
  · rw [hexp_pure]
    change bregmanDivergence counterexPsi p_t q₀ ≤ _
    linarith
  · rw [hexp_pure, hexp_pure, hexp_pure]
    change bregmanDivergence counterexPsi g₀ q₀ - bregmanDivergence counterexPsi p_t q₀ + 1 <
      bregmanDivergence counterexPsi g₀ p_t
    rw [hD_g_fw, hD_g_fs]
    have hnn1 : 0 ≤ t ^ 4 := by positivity
    have hnn2 : 0 ≤ (1 - t ^ 3) ^ 2 := sq_nonneg _
    linarith

end LiteralCounterexample

/-! ### 3. Sharp Repairs and Specializations of the Bregman Misfit-Gain Inequality -/

section BregmanMisfitGainRepairs

private lemma isOpen_pi_mem {X : Type*} [Finite X] {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) :
    IsOpen {u : X → EuclideanSpace ℝ (Fin n) | ∀ x, u x ∈ U} := by
  have heq : {u : X → EuclideanSpace ℝ (Fin n) | ∀ x, u x ∈ U} =
      ⋂ x : X, (fun u : X → EuclideanSpace ℝ (Fin n) ↦ u x) ⁻¹' U := by
    ext u; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun x ↦ hU_open.preimage (continuous_apply x)

private lemma isClosed_pi_mem {X : Type*} {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_closed : IsClosed S) :
    IsClosed {u : X → EuclideanSpace ℝ (Fin n) | ∀ x, u x ∈ S} := by
  have heq : {u : X → EuclideanSpace ℝ (Fin n) | ∀ x, u x ∈ S} =
      ⋂ x : X, (fun u : X → EuclideanSpace ℝ (Fin n) ↦ u x) ⁻¹' S := by
    ext u; simp
  rw [heq]
  exact isClosed_iInter fun x ↦ hS_closed.preimage (continuous_apply x)

private lemma continuousAt_sum {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} {f : ι → α → ℝ} {a : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i s hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_expBregman_left_of_open {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hC1 : ContDiffOn ℝ 1 ψ U)
    {u : X → EuclideanSpace ℝ (Fin n)} (hu : ∀ x, u x ∈ U)
    (v : X → EuclideanSpace ℝ (Fin n)) :
    ContinuousAt (fun w ↦ expBregman P ψ w v) u := by
  have heq : (fun w ↦ expBregman P ψ w v) =
      fun w ↦ ∑ x : X, (P x).toReal * bregmanDivergence ψ (w x) (v x) := by
    ext w; simp [expBregman_apply, expPMF_def]
  rw [heq]
  refine continuousAt_sum fun x _ ↦ continuousAt_const.mul ?_
  have hcont_pt : ContinuousAt (fun z ↦ bregmanDivergence ψ z (v x)) (u x) :=
    (continuousOn_bregmanDivergence_left hC1.continuousOn (v x)).continuousAt
      (hU_open.mem_nhds (hu x))
  exact hcont_pt.comp (f := fun w : X → EuclideanSpace ℝ (Fin n) ↦ w x)
    (continuous_apply x).continuousAt

private lemma continuousAt_expBregman_right_of_open {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hC1 : ContDiffOn ℝ 1 ψ U)
    (v : X → EuclideanSpace ℝ (Fin n))
    {u : X → EuclideanSpace ℝ (Fin n)} (hu : ∀ x, u x ∈ U) :
    ContinuousAt (fun w ↦ expBregman P ψ v w) u :=
  (continuousOn_expBregman_right P hU_open hC1 v).continuousAt
    ((isOpen_pi_mem hU_open).mem_nhds hu)

private lemma convex_comp_image {X Y Z : Type*} [AddCommMonoid Z] [Module ℝ Z]
    {F : Set (Y → Z)} (hF : Convex ℝ F) (h : X → Y) :
    Convex ℝ ((fun f ↦ f ∘ h) '' F) := by
  rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ a b ha hb hab
  refine ⟨a • f₁ + b • f₂, hF hf₁ hf₂ ha hb hab, ?_⟩
  ext x; simp

private lemma differentiableAt_of_c1_open {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hC1 : ContDiffOn ℝ 1 ψ U) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) :
    DifferentiableAt ℝ ψ u :=
  (hC1.differentiableOn one_ne_zero u hu).differentiableAt (hU_open.mem_nhds hu)

private lemma bregman_misfit_gain_of_projection {X : Type*} [Fintype X]
    {n d_s d_w : ℕ} (P : PMF X) (hP : ∀ x, P x ≠ 0)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hψ_sc : StrictConvexOn ℝ U ψ) (hψ_c1 : ContDiffOn ℝ 1 ψ U)
    (hψ_seq : IsSequentiallyConsistent ψ U)
    (h_s : X → EuclideanSpace ℝ (Fin d_s)) (h_w : X → EuclideanSpace ℝ (Fin d_w))
    (f_w : EuclideanSpace ℝ (Fin d_w) → EuclideanSpace ℝ (Fin n)) (hf_w : ∀ v, f_w v ∈ U)
    (g : X → EuclideanSpace ℝ (Fin n))
    (F : Set (EuclideanSpace ℝ (Fin d_s) → EuclideanSpace ℝ (Fin n)))
    (hF_mem : ∀ f ∈ F, ∀ v, f v ∈ U)
    (hreal : ∃ f_star ∈ F, g = f_star ∘ h_s)
    (hF_conv : Convex ℝ F)
    {g_proj : X → EuclideanSpace ℝ (Fin n)}
    (hg_proj_U : ∀ x, g_proj x ∈ U)
    (hg_proj : IsExpBregmanProjection P ψ (closure ((fun f ↦ f ∘ h_s) '' F))
      (f_w ∘ h_w) g_proj) :
    ∀ ε > 0, ∃ δ > 0, ∀ f_s ∈ F,
      expBregman P ψ (f_s ∘ h_s) (f_w ∘ h_w) ≤
        sInf {r : ℝ | ∃ f ∈ F, r = expBregman P ψ (f ∘ h_s) (f_w ∘ h_w)} + δ →
      expBregman P ψ g (f_s ∘ h_s) ≤
        expBregman P ψ g (f_w ∘ h_w) - expBregman P ψ (f_s ∘ h_s) (f_w ∘ h_w) + ε := by
  have : Nonempty X := P.isProbDist_toProbDist.nonempty
  let S : Set (X → EuclideanSpace ℝ (Fin n)) := (fun f ↦ f ∘ h_s) '' F
  let W : Set (X → EuclideanSpace ℝ (Fin n)) := closure S
  let I : Set ℝ := {r : ℝ | ∃ f ∈ F, r = expBregman P ψ (f ∘ h_s) (f_w ∘ h_w)}
  have ⟨hg_proj_W, hg_proj_min⟩ := isExpBregmanProjection_iff.mp hg_proj
  have hW_conv : Convex ℝ W := (convex_comp_image hF_conv h_s).closure
  obtain ⟨f_star, hf_starF, rfl⟩ := hreal
  have hgW : f_star ∘ h_s ∈ W := subset_closure ⟨f_star, hf_starF, rfl⟩
  have hdiff : ∀ u ∈ U, DifferentiableAt ℝ ψ u :=
    fun u hu ↦ differentiableAt_of_c1_open hU_open hψ_c1 hu
  have hnonneg : ∀ x ∈ U, ∀ y ∈ U, 0 ≤ bregmanDivergence ψ x y :=
    bregmanDivergence_nonneg_of_convexOn hU_conv hψ_sc.convexOn hdiff
  have hcont_left : ContinuousAt (fun u ↦ expBregman P ψ u (f_w ∘ h_w)) g_proj :=
    continuousAt_expBregman_left_of_open P hU_open hψ_c1 hg_proj_U (f_w ∘ h_w)
  have hcont_right : ContinuousAt (fun u ↦ expBregman P ψ (f_star ∘ h_s) u) g_proj :=
    continuousAt_expBregman_right_of_open P hU_open hψ_c1 (f_star ∘ h_s) hg_proj_U
  have hsInf_eq : expBregman P ψ g_proj (f_w ∘ h_w) = sInf I := by
    have hIne : I.Nonempty := ⟨expBregman P ψ (f_star ∘ h_s) (f_w ∘ h_w), f_star, hf_starF, rfl⟩
    have hIbdd : BddBelow I := ⟨expBregman P ψ g_proj (f_w ∘ h_w), by
      rintro r ⟨f, hf, rfl⟩
      exact hg_proj_min (f ∘ h_s) (subset_closure ⟨f, hf, rfl⟩)⟩
    apply le_antisymm
    · refine le_csInf hIne ?_
      rintro r ⟨f, hf, rfl⟩
      exact hg_proj_min (f ∘ h_s) (subset_closure ⟨f, hf, rfl⟩)
    · refine le_of_forall_pos_le_add fun η hη ↦ ?_
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont_left η hη
      obtain ⟨u, huS, hu_dist⟩ := Metric.mem_closure_iff.mp hg_proj_W r hr_pos
      rcases huS with ⟨f, hf, rfl⟩
      have hclose := hr (by simpa [dist_comm] using hu_dist)
      rw [Real.dist_eq] at hclose
      have hle_inf : sInf I ≤ expBregman P ψ (f ∘ h_s) (f_w ∘ h_w) :=
        csInf_le hIbdd ⟨f, hf, rfl⟩
      linarith [(abs_lt.mp hclose).2]
  have hpyth_g : expBregman P ψ (f_star ∘ h_s) g_proj + expBregman P ψ g_proj (f_w ∘ h_w) ≤
      expBregman P ψ (f_star ∘ h_s) (f_w ∘ h_w) :=
    expBregman_pythagorean_ineq P hU_open hψ_c1 hW_conv hg_proj_U
      (fun x ↦ hf_w (h_w x)) hg_proj (f_star ∘ h_s) hgW
  intro ε hε
  have hΦ_cont : ContinuousAt
      (fun u ↦ expBregman P ψ (f_star ∘ h_s) u + expBregman P ψ u (f_w ∘ h_w)) g_proj :=
    hcont_right.add hcont_left
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.continuousAt_iff.mp hΦ_cont ε hε
  let ε₂ : ℝ := ε₁ / 2
  have hε₂_pos : 0 < ε₂ := half_pos hε₁_pos
  have hseq_delta : ∀ x : X, ∃ δx > 0, ∀ v ∈ U,
      bregmanDivergence ψ v (g_proj x) ≤ δx → ‖v - g_proj x‖ ≤ ε₂ := fun x ↦
    (isSequentiallyConsistent_iff_forall_exists_delta hnonneg).mp hψ_seq
      (g_proj x) (hg_proj_U x) ε₂ hε₂_pos
  choose δx hδx_pos hδx_prop using hseq_delta
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δx
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hδx_pos x
  have hδ₀_le : ∀ x : X, δ₀ ≤ δx x := fun x ↦ Finset.inf'_le δx (Finset.mem_univ x)
  obtain ⟨pmin, hpmin_pos, hpmin_le⟩ := exists_min_pmf_weight P hP
  refine ⟨pmin * δ₀, mul_pos hpmin_pos hδ₀_pos, fun f_s hf_s happrox ↦ ?_⟩
  have hpyth_fs : expBregman P ψ (f_s ∘ h_s) g_proj + expBregman P ψ g_proj (f_w ∘ h_w) ≤
      expBregman P ψ (f_s ∘ h_s) (f_w ∘ h_w) :=
    expBregman_pythagorean_ineq P hU_open hψ_c1 hW_conv hg_proj_U
      (fun x ↦ hf_w (h_w x)) hg_proj (f_s ∘ h_s) (subset_closure ⟨f_s, hf_s, rfl⟩)
  have hD_fs_proj : expBregman P ψ (f_s ∘ h_s) g_proj ≤ pmin * δ₀ := by
    linarith [hsInf_eq]
  have hcoord : ∀ x : X, ‖(f_s ∘ h_s) x - g_proj x‖ ≤ ε₂ := by
    intro x
    have hsingle : (P x).toReal * bregmanDivergence ψ ((f_s ∘ h_s) x) (g_proj x) ≤
        expBregman P ψ (f_s ∘ h_s) g_proj := by
      rw [expBregman_apply, expPMF_def]
      exact Finset.single_le_sum
        (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (hnonneg _ (hF_mem f_s hf_s (h_s y)) _ (hg_proj_U y)))
        (Finset.mem_univ x)
    have hmul : pmin * bregmanDivergence ψ ((f_s ∘ h_s) x) (g_proj x) ≤ pmin * δ₀ := by
      have h1 : pmin * bregmanDivergence ψ ((f_s ∘ h_s) x) (g_proj x) ≤
          (P x).toReal * bregmanDivergence ψ ((f_s ∘ h_s) x) (g_proj x) :=
        mul_le_mul_of_nonneg_right (hpmin_le x)
          (hnonneg _ (hF_mem f_s hf_s (h_s x)) _ (hg_proj_U x))
      linarith
    have hDx : bregmanDivergence ψ ((f_s ∘ h_s) x) (g_proj x) ≤ δx x :=
      le_trans (le_of_mul_le_mul_left hmul hpmin_pos) (hδ₀_le x)
    exact hδx_prop x ((f_s ∘ h_s) x) (hF_mem f_s hf_s (h_s x)) hDx
  have hdist : dist (f_s ∘ h_s) g_proj < ε₁ := by
    rw [dist_eq_norm]
    have hle : ‖(f_s ∘ h_s) - g_proj‖ ≤ ε₂ :=
      (pi_norm_le_iff_of_nonneg hε₂_pos.le).mpr hcoord
    exact lt_of_le_of_lt hle (half_lt_self hε₁_pos)
  have hΦ_close := hε₁ hdist
  rw [Real.dist_eq] at hΦ_close
  linarith [(abs_lt.mp hΦ_close).2]

/-- Repair A of the Bregman Misfit-Gain Inequality: under boundary steepness (`IsBoundarySteep`)
and convex continuous extension of `ψ` to `closure U`, no extra closure hypothesis on `F` is
needed. -/
theorem bregman_misfit_gain_of_steep {X : Type*} [Fintype X] {n d_s d_w : ℕ}
    (P : PMF X) (hP : ∀ x, P x ≠ 0)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hψ_sc : StrictConvexOn ℝ U ψ) (hψ_c1 : ContDiffOn ℝ 1 ψ U)
    (hψ_cont_cl : ContinuousOn ψ (closure U)) (hψ_conv_cl : ConvexOn ℝ (closure U) ψ)
    (hψ_steep : IsBoundarySteep ψ U) (hψ_seq : IsSequentiallyConsistent ψ U)
    (h_s : X → EuclideanSpace ℝ (Fin d_s)) (h_w : X → EuclideanSpace ℝ (Fin d_w))
    (f_w : EuclideanSpace ℝ (Fin d_w) → EuclideanSpace ℝ (Fin n)) (hf_w : ∀ v, f_w v ∈ U)
    (g : X → EuclideanSpace ℝ (Fin n)) (hg : ∀ x, g x ∈ U)
    (F : Set (EuclideanSpace ℝ (Fin d_s) → EuclideanSpace ℝ (Fin n)))
    (hF_mem : ∀ f ∈ F, ∀ v, f v ∈ U)
    (hreal : ∃ f_star ∈ F, g = f_star ∘ h_s)
    (hF_conv : Convex ℝ F) :
    ∀ ε > 0, ∃ δ > 0, ∀ f_s ∈ F,
      expBregman P ψ (f_s ∘ h_s) (f_w ∘ h_w) ≤
        sInf {r : ℝ | ∃ f ∈ F, r = expBregman P ψ (f ∘ h_s) (f_w ∘ h_w)} + δ →
      expBregman P ψ g (f_s ∘ h_s) ≤
        expBregman P ψ g (f_w ∘ h_w) - expBregman P ψ (f_s ∘ h_s) (f_w ∘ h_w) + ε := by
  let S : Set (X → EuclideanSpace ℝ (Fin n)) := (fun f ↦ f ∘ h_s) '' F
  let W : Set (X → EuclideanSpace ℝ (Fin n)) := closure S
  have hW_cl : W ⊆ {u | ∀ x, u x ∈ closure U} := by
    refine closure_minimal ?_ (isClosed_pi_mem isClosed_closure)
    rintro _ ⟨f, hf, rfl⟩ x
    exact subset_closure (hF_mem f hf (h_s x))
  obtain ⟨f_star, hf_starF, hg_eq⟩ := hreal
  have hWU_ne : (W ∩ {u | ∀ x, u x ∈ U}).Nonempty :=
    ⟨g, hg_eq ▸ subset_closure ⟨f_star, hf_starF, rfl⟩, hg⟩
  obtain ⟨g_proj, ⟨hg_proj_U, hg_proj⟩, _⟩ :=
    existsUnique_expBregmanProjection_of_steep P hP hU_open hU_conv hψ_sc hψ_conv_cl
      hψ_cont_cl hψ_c1 hψ_steep hW_cl hWU_ne isClosed_closure
      (convex_comp_image hF_conv h_s).closure (fun x ↦ hf_w (h_w x))
  exact bregman_misfit_gain_of_projection P hP ψ U hU_open hU_conv hψ_sc hψ_c1 hψ_seq
    h_s h_w f_w hf_w g F hF_mem ⟨f_star, hf_starF, hg_eq⟩ hF_conv hg_proj_U hg_proj

/-- Repair B of the Bregman Misfit-Gain Inequality: dropping boundary conditions on `ψ` and
instead assuming `closure ((fun f ↦ f ∘ h_s) '' F) ⊆ {u | ∀ x, u x ∈ U}` (automatic when
`U = Set.univ`). -/
theorem bregman_misfit_gain_of_closure_subset {X : Type*} [Fintype X] {n d_s d_w : ℕ}
    (P : PMF X) (hP : ∀ x, P x ≠ 0)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hψ_sc : StrictConvexOn ℝ U ψ) (hψ_c1 : ContDiffOn ℝ 1 ψ U)
    (hψ_seq : IsSequentiallyConsistent ψ U)
    (h_s : X → EuclideanSpace ℝ (Fin d_s)) (h_w : X → EuclideanSpace ℝ (Fin d_w))
    (f_w : EuclideanSpace ℝ (Fin d_w) → EuclideanSpace ℝ (Fin n)) (hf_w : ∀ v, f_w v ∈ U)
    (g : X → EuclideanSpace ℝ (Fin n))
    (F : Set (EuclideanSpace ℝ (Fin d_s) → EuclideanSpace ℝ (Fin n)))
    (hF_mem : ∀ f ∈ F, ∀ v, f v ∈ U)
    (hreal : ∃ f_star ∈ F, g = f_star ∘ h_s)
    (hF_conv : Convex ℝ F)
    (hW_sub : closure ((fun f ↦ f ∘ h_s) '' F) ⊆ {u | ∀ x, u x ∈ U}) :
    ∀ ε > 0, ∃ δ > 0, ∀ f_s ∈ F,
      expBregman P ψ (f_s ∘ h_s) (f_w ∘ h_w) ≤
        sInf {r : ℝ | ∃ f ∈ F, r = expBregman P ψ (f ∘ h_s) (f_w ∘ h_w)} + δ →
      expBregman P ψ g (f_s ∘ h_s) ≤
        expBregman P ψ g (f_w ∘ h_w) - expBregman P ψ (f_s ∘ h_s) (f_w ∘ h_w) + ε := by
  obtain ⟨f_star, hf_starF, hg_eq⟩ := hreal
  have hW_ne : (closure ((fun f ↦ f ∘ h_s) '' F)).Nonempty :=
    ⟨g, hg_eq ▸ subset_closure ⟨f_star, hf_starF, rfl⟩⟩
  obtain ⟨g_proj, hg_proj, _⟩ :=
    existsUnique_expBregmanProjection P hP hU_open hU_conv hψ_sc hψ_c1 hW_sub hW_ne
      isClosed_closure (convex_comp_image hF_conv h_s).closure (fun x ↦ hf_w (h_w x))
  exact bregman_misfit_gain_of_projection P hP ψ U hU_open hU_conv hψ_sc hψ_c1 hψ_seq
    h_s h_w f_w hf_w g F hF_mem ⟨f_star, hf_starF, hg_eq⟩ hF_conv
    (hW_sub (isExpBregmanProjection_iff.mp hg_proj).1) hg_proj

/-- Exact-minimizer (`ε = 0`) Bregman Misfit-Gain Inequality when `f_s ∈ F` attains the infimum
of expected Bregman divergence to `f_w ∘ h_w`. -/
theorem bregman_misfit_gain_of_isMin {X : Type*} [Fintype X] {n d_s d_w : ℕ}
    (P : PMF X)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (hU_open : IsOpen U) (hψ_c1 : ContDiffOn ℝ 1 ψ U)
    (h_s : X → EuclideanSpace ℝ (Fin d_s)) (h_w : X → EuclideanSpace ℝ (Fin d_w))
    (f_w : EuclideanSpace ℝ (Fin d_w) → EuclideanSpace ℝ (Fin n)) (hf_w : ∀ v, f_w v ∈ U)
    (g : X → EuclideanSpace ℝ (Fin n))
    (F : Set (EuclideanSpace ℝ (Fin d_s) → EuclideanSpace ℝ (Fin n)))
    (hF_mem : ∀ f ∈ F, ∀ v, f v ∈ U)
    (hreal : ∃ f_star ∈ F, g = f_star ∘ h_s)
    (hF_conv : Convex ℝ F)
    {f_s : EuclideanSpace ℝ (Fin d_s) → EuclideanSpace ℝ (Fin n)}
    (hf_s : f_s ∈ F)
    (hf_s_min : ∀ f ∈ F,
      expBregman P ψ (f_s ∘ h_s) (f_w ∘ h_w) ≤ expBregman P ψ (f ∘ h_s) (f_w ∘ h_w)) :
    expBregman P ψ g (f_s ∘ h_s) ≤
      expBregman P ψ g (f_w ∘ h_w) - expBregman P ψ (f_s ∘ h_s) (f_w ∘ h_w) := by
  obtain ⟨f_star, hf_starF, rfl⟩ := hreal
  have hproj : IsExpBregmanProjection P ψ ((fun f ↦ f ∘ h_s) '' F) (f_w ∘ h_w) (f_s ∘ h_s) := by
    rw [isExpBregmanProjection_iff]
    refine ⟨⟨f_s, hf_s, rfl⟩, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact hf_s_min f hf
  have hpyth := expBregman_pythagorean_ineq P hU_open hψ_c1
    (convex_comp_image hF_conv h_s) (p := f_s ∘ h_s) (z := f_w ∘ h_w)
    (fun x ↦ hF_mem f_s hf_s (h_s x)) (fun x ↦ hf_w (h_w x)) hproj
    (f_star ∘ h_s) ⟨f_star, hf_starF, rfl⟩
  linarith

private lemma strictConvexOn_half_norm_sq (n : ℕ) :
    StrictConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hnorm_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
  have hexp : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have hsub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hid : a * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖y‖ ^ 2) -
      (1 / 2 : ℝ) * ‖a • x + b • y‖ ^ 2 = (1 / 2 : ℝ) * a * b * ‖x - y‖ ^ 2 := by
    rw [hexp, hsub]
    have ha1 : a = 1 - b := by linarith
    rw [ha1]
    ring
  have hpos : 0 < (1 / 2 : ℝ) * a * b * ‖x - y‖ ^ 2 := by positivity
  linarith

private lemma contDiffOn_half_norm_sq (n : ℕ) :
    ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) Set.univ := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) =
      fun z ↦ (1 / 2 : ℝ) * ⟪z, z⟫_ℝ := by
    ext z; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)).contDiffOn

private lemma half_norm_sq_isSequentiallyConsistent (n : ℕ) :
    IsSequentiallyConsistent (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      Set.univ := by
  intro y _ x _ hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun k ↦ ‖x k - y‖ ^ 2) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k ↦ 2 * bregmanDivergence
        (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (x k) y) atTop (𝓝 0) := by
      simpa using hlim.const_mul 2
    refine h2.congr fun k ↦ ?_
    rw [_root_.bregmanDivergence_half_norm_sq]
    ring
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖x k - y‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Squared $\ell_2$ specialization of the Bregman Misfit-Gain Inequality. -/
theorem squaredLoss_misfit_gain {X : Type*} [Fintype X] {n d_s d_w : ℕ}
    (P : PMF X) (hP : ∀ x, P x ≠ 0)
    (h_s : X → EuclideanSpace ℝ (Fin d_s)) (h_w : X → EuclideanSpace ℝ (Fin d_w))
    (f_w : EuclideanSpace ℝ (Fin d_w) → EuclideanSpace ℝ (Fin n))
    (g : X → EuclideanSpace ℝ (Fin n))
    (F : Set (EuclideanSpace ℝ (Fin d_s) → EuclideanSpace ℝ (Fin n)))
    (hreal : ∃ f_star ∈ F, g = f_star ∘ h_s)
    (hF_conv : Convex ℝ F) :
    ∀ ε > 0, ∃ δ > 0, ∀ f_s ∈ F,
      expPMF P (fun x ↦ ‖f_s (h_s x) - f_w (h_w x)‖ ^ 2) ≤
        sInf {r : ℝ | ∃ f ∈ F, r = expPMF P (fun x ↦ ‖f (h_s x) - f_w (h_w x)‖ ^ 2)} + δ →
      expPMF P (fun x ↦ ‖g x - f_s (h_s x)‖ ^ 2) ≤
        expPMF P (fun x ↦ ‖g x - f_w (h_w x)‖ ^ 2) -
          expPMF P (fun x ↦ ‖f_s (h_s x) - f_w (h_w x)‖ ^ 2) + ε := by
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hexp_eq : ∀ u v : X → EuclideanSpace ℝ (Fin n),
      expBregman P ψ u v = (1 / 2 : ℝ) * expPMF P (fun x ↦ ‖u x - v x‖ ^ 2) := fun u v ↦ by
    simp only [expBregman_apply, ψ, _root_.bregmanDivergence_half_norm_sq, expPMF_mul_left]
  obtain ⟨f_star, hf_starF, hg_eq⟩ := hreal
  have hmain := bregman_misfit_gain_of_closure_subset P hP ψ Set.univ isOpen_univ convex_univ
    (strictConvexOn_half_norm_sq n) (contDiffOn_half_norm_sq n)
    (half_norm_sq_isSequentiallyConsistent n) h_s h_w f_w (fun _ ↦ trivial) g
    F (fun _ _ _ ↦ trivial) ⟨f_star, hf_starF, hg_eq⟩ hF_conv (fun _ _ _ ↦ trivial)
  let I₁ : Set ℝ := {r : ℝ | ∃ f ∈ F, r = expBregman P ψ (f ∘ h_s) (f_w ∘ h_w)}
  let I₂ : Set ℝ := {r : ℝ | ∃ f ∈ F, r = expPMF P (fun x ↦ ‖f (h_s x) - f_w (h_w x)‖ ^ 2)}
  have hI₂_ne : I₂.Nonempty :=
    ⟨expPMF P (fun x ↦ ‖f_star (h_s x) - f_w (h_w x)‖ ^ 2), f_star, hf_starF, rfl⟩
  have hI₁_ne : I₁.Nonempty :=
    ⟨expBregman P ψ (f_star ∘ h_s) (f_w ∘ h_w), f_star, hf_starF, rfl⟩
  have hI₂_bdd : BddBelow I₂ := ⟨0, by
    rintro r ⟨f, _, rfl⟩
    exact expPMF_nonneg P fun x ↦ sq_nonneg _⟩
  have hI₁_bdd : BddBelow I₁ := ⟨0, by
    rintro r ⟨f, _, rfl⟩
    rw [hexp_eq]
    exact mul_nonneg (by norm_num) (expPMF_nonneg P fun x ↦ sq_nonneg _)⟩
  have hsInf_scale : sInf I₁ = (1 / 2 : ℝ) * sInf I₂ := by
    apply le_antisymm
    · have hle : 2 * sInf I₁ ≤ sInf I₂ := by
        refine le_csInf hI₂_ne ?_
        rintro r ⟨f, hf, rfl⟩
        have h := csInf_le hI₁_bdd ⟨f, hf, rfl⟩
        rw [hexp_eq] at h
        dsimp only [Function.comp_apply] at h
        linarith
      linarith
    · refine le_csInf hI₁_ne ?_
      rintro r ⟨f, hf, rfl⟩
      rw [hexp_eq]
      exact mul_le_mul_of_nonneg_left (csInf_le hI₂_bdd ⟨f, hf, rfl⟩) (by norm_num)
  intro ε hε
  obtain ⟨δ', hδ'_pos, hδ'⟩ := hmain (ε / 2) (half_pos hε)
  refine ⟨2 * δ', by positivity, fun f_s hf_s happrox ↦ ?_⟩
  have happrox' : expBregman P ψ (f_s ∘ h_s) (f_w ∘ h_w) ≤ sInf I₁ + δ' := by
    rw [hexp_eq, hsInf_scale]
    dsimp only [Function.comp_apply]
    linarith
  have hres := hδ' f_s hf_s happrox'
  rw [hexp_eq, hexp_eq, hexp_eq] at hres
  dsimp only [Function.comp_apply] at hres
  linarith

end BregmanMisfitGainRepairs

/-! ### 4. Convex Classification Corollaries -/

section ConvexClassificationCorollaries

/-- Multi-class Cross-Entropy Misfit-Gain Inequality for convex function classes
mapping into the open reduced probability simplex. -/
theorem multiClass_misfit_gain_convex {X : Type*} [Fintype X] {m d_s d_w : ℕ}
    (P : PMF X) (hP : ∀ x, P x ≠ 0)
    (h_s : X → EuclideanSpace ℝ (Fin d_s)) (h_w : X → EuclideanSpace ℝ (Fin d_w))
    (f_w : EuclideanSpace ℝ (Fin d_w) → EuclideanSpace ℝ (Fin m))
    (hf_w : ∀ v, f_w v ∈ interior (TauCeti.fullSimplex m))
    (g : X → EuclideanSpace ℝ (Fin m)) (hg : ∀ x, g x ∈ interior (TauCeti.fullSimplex m))
    (F : Set (EuclideanSpace ℝ (Fin d_s) → EuclideanSpace ℝ (Fin m)))
    (hF_mem : ∀ f ∈ F, ∀ v, f v ∈ interior (TauCeti.fullSimplex m))
    (hreal : ∃ f_star ∈ F, g = f_star ∘ h_s)
    (hF_conv : Convex ℝ F) :
    ∀ ε > 0, ∃ δ > 0, ∀ f_s ∈ F,
      expPMF P (fun x ↦ InformationTheory.discreteKLDiv
          (simplexEmbed (f_s (h_s x))) (simplexEmbed (f_w (h_w x)))) ≤
        sInf {r : ℝ | ∃ f ∈ F, r = expPMF P (fun x ↦
          InformationTheory.discreteKLDiv
            (simplexEmbed (f (h_s x))) (simplexEmbed (f_w (h_w x))))} + δ →
      expPMF P (fun x ↦
          multiCrossEntropy (simplexEmbed (g x)) (simplexEmbed (f_s (h_s x)))) ≤
        expPMF P (fun x ↦
            multiCrossEntropy (simplexEmbed (g x)) (simplexEmbed (f_w (h_w x)))) -
          expPMF P (fun x ↦
            InformationTheory.discreteKLDiv
              (simplexEmbed (f_s (h_s x))) (simplexEmbed (f_w (h_w x)))) + ε := by
  have hcont_cl :
      ContinuousOn (negEntropyGen (m := m)) (closure (interior (TauCeti.fullSimplex m))) := by
    rw [TauCeti.closure_interior_fullSimplex]; exact continuousOn_negEntropyGen_closure m
  have hconv_cl :
      ConvexOn ℝ (closure (interior (TauCeti.fullSimplex m))) (negEntropyGen (m := m)) := by
    rw [TauCeti.closure_interior_fullSimplex]; exact convexOn_negEntropyGen_closure m
  have hsteep : IsBoundarySteep (negEntropyGen (m := m)) (interior (TauCeti.fullSimplex m)) :=
    isBoundarySteep_iff.mpr fun _ hb _ hu ↦ negEntropyGen_steep hb hu
  have hmain := bregman_misfit_gain_of_steep P hP (negEntropyGen (m := m))
    (interior (TauCeti.fullSimplex m)) isOpen_interior (TauCeti.convex_fullSimplex m).interior
    (strictConvexOn_negEntropyGen m) (contDiffOn_negEntropyGen m) hcont_cl hconv_cl hsteep
    (negEntropyGen_isSequentiallyConsistent m) h_s h_w f_w hf_w g hg F hF_mem hreal hF_conv
  have hkl_eq : ∀ u v : X → EuclideanSpace ℝ (Fin m),
      (∀ x, u x ∈ interior (TauCeti.fullSimplex m)) →
      (∀ x, v x ∈ interior (TauCeti.fullSimplex m)) →
      expBregman P negEntropyGen u v =
        expPMF P (fun x ↦
          InformationTheory.discreteKLDiv (simplexEmbed (u x)) (simplexEmbed (v x))) := by
    intro u v hu hv
    rw [expBregman_apply]
    congr 1
    ext x
    exact bregmanDivergence_negEntropyGen_eq_discreteKLDiv (interior_subset (hu x)) (hv x)
  have hxe_eq : ∀ v : X → EuclideanSpace ℝ (Fin m),
      (∀ x, v x ∈ interior (TauCeti.fullSimplex m)) →
      expPMF P (fun x ↦ multiCrossEntropy (simplexEmbed (g x)) (simplexEmbed (v x))) =
        expPMF P (fun x ↦
            InformationTheory.discreteKLDiv (simplexEmbed (g x)) (simplexEmbed (v x))) +
          expPMF P (fun x ↦ InformationTheory.finiteShannonEntropy (simplexEmbed (g x))) := by
    intro v hv
    rw [← expPMF_add]
    congr 1
    ext x
    exact multiCrossEntropy_eq_discreteKLDiv_add_finiteShannonEntropy
      (Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex (hg x))).1
      (Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex (hv x))).1
  have hset_eq :
      {r : ℝ | ∃ f ∈ F, r = expBregman P negEntropyGen (f ∘ h_s) (f_w ∘ h_w)} =
      {r : ℝ | ∃ f ∈ F, r = expPMF P (fun x ↦
        InformationTheory.discreteKLDiv
          (simplexEmbed (f (h_s x))) (simplexEmbed (f_w (h_w x))))} := by
    ext r
    constructor <;> (rintro ⟨f, hf, rfl⟩; refine ⟨f, hf, ?_⟩)
    · exact hkl_eq (f ∘ h_s) (f_w ∘ h_w) (fun x ↦ hF_mem f hf (h_s x)) (fun x ↦ hf_w (h_w x))
    · exact (hkl_eq (f ∘ h_s) (f_w ∘ h_w)
        (fun x ↦ hF_mem f hf (h_s x)) (fun x ↦ hf_w (h_w x))).symm
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hmain ε hε
  refine ⟨δ, hδ_pos, fun f_s hf_s happrox ↦ ?_⟩
  have happrox' : expBregman P negEntropyGen (f_s ∘ h_s) (f_w ∘ h_w) ≤
      sInf {r : ℝ | ∃ f ∈ F, r = expBregman P negEntropyGen (f ∘ h_s) (f_w ∘ h_w)} + δ := by
    rw [hset_eq, hkl_eq (f_s ∘ h_s) (f_w ∘ h_w)
      (fun x ↦ hF_mem f_s hf_s (h_s x)) (fun x ↦ hf_w (h_w x))]
    exact happrox
  have hres := hδ f_s hf_s happrox'
  rw [hkl_eq g (f_s ∘ h_s) hg (fun x ↦ hF_mem f_s hf_s (h_s x)),
    hkl_eq g (f_w ∘ h_w) hg (fun x ↦ hf_w (h_w x)),
    hkl_eq (f_s ∘ h_s) (f_w ∘ h_w) (fun x ↦ hF_mem f_s hf_s (h_s x)) (fun x ↦ hf_w (h_w x))]
    at hres
  dsimp only [Function.comp_apply] at hres
  rw [hxe_eq (fun x ↦ f_s (h_s x)) (fun x ↦ hF_mem f_s hf_s (h_s x)),
    hxe_eq (fun x ↦ f_w (h_w x)) (fun x ↦ hf_w (h_w x))]
  linarith

private def toEucl1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ r)

private lemma toEucl1_apply (r : ℝ) (i : Fin 1) : toEucl1 r i = r := rfl

private lemma toEucl1_mem_interior_fullSimplex_iff {r : ℝ} :
    toEucl1 r ∈ interior (TauCeti.fullSimplex 1) ↔ r ∈ Ioo (0 : ℝ) 1 := by
  rw [TauCeti.mem_interior_fullSimplex_iff]
  simp [toEucl1]

private lemma simplexEmbed_toEucl1 (r : ℝ) :
    simplexEmbed (toEucl1 r) = ProbabilityTheory.binaryPrior r := by
  ext i
  fin_cases i
  · change simplexEmbed (toEucl1 r) (0 : Fin 1).castSucc = ProbabilityTheory.binaryPrior r 0
    rw [simplexEmbed_castSucc, toEucl1_apply, ProbabilityTheory.binaryPrior_zero]
  · change simplexEmbed (toEucl1 r) (Fin.last 1) = ProbabilityTheory.binaryPrior r 1
    rw [simplexEmbed_last, ProbabilityTheory.binaryPrior_one]
    simp [toEucl1_apply]

private lemma expBregman_negEntropyGen_toEucl1 {X : Type*} [Fintype X] (P : PMF X)
    {u v : X → ℝ} (hu : ∀ x, u x ∈ Ioo (0 : ℝ) 1) (hv : ∀ x, v x ∈ Ioo (0 : ℝ) 1) :
    expBregman P (negEntropyGen (m := 1)) (fun x ↦ toEucl1 (u x)) (fun x ↦ toEucl1 (v x)) =
      expPMF P (fun x ↦ InformationTheory.binaryKLDiv (u x) (v x)) := by
  rw [expBregman_apply]
  congr 1
  ext x
  have hu' : toEucl1 (u x) ∈ TauCeti.fullSimplex 1 :=
    interior_subset (toEucl1_mem_interior_fullSimplex_iff.mpr (hu x))
  have hv' : toEucl1 (v x) ∈ interior (TauCeti.fullSimplex 1) :=
    toEucl1_mem_interior_fullSimplex_iff.mpr (hv x)
  rw [bregmanDivergence_negEntropyGen_eq_discreteKLDiv hu' hv',
    simplexEmbed_toEucl1, simplexEmbed_toEucl1, ← binaryKLDiv_eq_discreteKLDiv]

/-- Binary Cross-Entropy Misfit-Gain Inequality for convex function classes mapping into `(0, 1)`,
derived as the `m = 1` specialization of `multiClass_misfit_gain_convex`. -/
theorem crossEntropy_misfit_gain_convex {X : Type*} [Fintype X] {d_s d_w : ℕ}
    (P : PMF X) (hP : ∀ x, P x ≠ 0)
    (h_s : X → EuclideanSpace ℝ (Fin d_s)) (h_w : X → EuclideanSpace ℝ (Fin d_w))
    (f_w : EuclideanSpace ℝ (Fin d_w) → ℝ) (hf_w : ∀ v, f_w v ∈ Ioo (0 : ℝ) 1)
    (g : X → ℝ) (hg : ∀ x, g x ∈ Ioo (0 : ℝ) 1)
    (F : Set (EuclideanSpace ℝ (Fin d_s) → ℝ))
    (hF_mem : ∀ f ∈ F, ∀ v, f v ∈ Ioo (0 : ℝ) 1)
    (hreal : ∃ f_star ∈ F, g = f_star ∘ h_s)
    (hF_conv : Convex ℝ F) :
    ∀ ε > 0, ∃ δ > 0, ∀ f_s ∈ F,
      expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f_s (h_s x)) (f_w (h_w x))) ≤
        sInf {r : ℝ | ∃ f ∈ F, r = expPMF P (fun x ↦
          InformationTheory.binaryKLDiv (f (h_s x)) (f_w (h_w x)))} + δ →
      expPMF P (fun x ↦ binCrossEntropy (g x) (f_s (h_s x))) ≤
        expPMF P (fun x ↦ binCrossEntropy (g x) (f_w (h_w x))) -
          expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f_s (h_s x)) (f_w (h_w x))) + ε := by
  let liftF : (EuclideanSpace ℝ (Fin d_s) → ℝ) →
      (EuclideanSpace ℝ (Fin d_s) → EuclideanSpace ℝ (Fin 1)) := fun f v ↦ toEucl1 (f v)
  let F' : Set (EuclideanSpace ℝ (Fin d_s) → EuclideanSpace ℝ (Fin 1)) := liftF '' F
  have hF'_mem : ∀ f' ∈ F', ∀ v, f' v ∈ interior (TauCeti.fullSimplex 1) := by
    rintro _ ⟨f, hf, rfl⟩ v
    exact toEucl1_mem_interior_fullSimplex_iff.mpr (hF_mem f hf v)
  have hF'_conv : Convex ℝ F' := by
    rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ a b ha hb hab
    refine ⟨a • f₁ + b • f₂, hF_conv hf₁ hf₂ ha hb hab, ?_⟩
    ext v i
    simp [liftF, toEucl1]
  obtain ⟨f_star, hf_starF, hg_eq⟩ := hreal
  have hreal' : ∃ f_star' ∈ F', (fun x ↦ toEucl1 (g x)) = f_star' ∘ h_s :=
    ⟨liftF f_star, ⟨f_star, hf_starF, rfl⟩, by ext x i; simp [hg_eq, liftF]⟩
  have hmain := multiClass_misfit_gain_convex P hP h_s h_w
    (fun v ↦ toEucl1 (f_w v)) (fun v ↦ toEucl1_mem_interior_fullSimplex_iff.mpr (hf_w v))
    (fun x ↦ toEucl1 (g x)) (fun x ↦ toEucl1_mem_interior_fullSimplex_iff.mpr (hg x))
    F' hF'_mem hreal' hF'_conv
  have hkl : ∀ p q : ℝ, InformationTheory.discreteKLDiv
      (simplexEmbed (toEucl1 p)) (simplexEmbed (toEucl1 q)) =
      InformationTheory.binaryKLDiv p q := fun p q ↦ by
    rw [simplexEmbed_toEucl1, simplexEmbed_toEucl1, ← binaryKLDiv_eq_discreteKLDiv]
  have hxe : ∀ p q : ℝ,
      multiCrossEntropy (simplexEmbed (toEucl1 p)) (simplexEmbed (toEucl1 q)) =
        binCrossEntropy p q := fun p q ↦ by
    rw [simplexEmbed_toEucl1, simplexEmbed_toEucl1, ← binCrossEntropy_eq_multiCrossEntropy]
  have hset :
      {r : ℝ | ∃ f' ∈ F', r = expPMF P (fun x ↦ InformationTheory.discreteKLDiv
        (simplexEmbed (f' (h_s x))) (simplexEmbed (toEucl1 (f_w (h_w x)))))} =
      {r : ℝ | ∃ f ∈ F, r = expPMF P (fun x ↦
        InformationTheory.binaryKLDiv (f (h_s x)) (f_w (h_w x)))} := by
    ext r
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨f, hf, ?_⟩
      simp only [liftF, hkl]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨liftF f, ⟨f, hf, rfl⟩, ?_⟩
      simp only [liftF, hkl]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hmain ε hε
  refine ⟨δ, hδ_pos, fun f_s hf_s happrox ↦ ?_⟩
  have happrox' : expPMF P (fun x ↦ InformationTheory.discreteKLDiv
      (simplexEmbed (liftF f_s (h_s x))) (simplexEmbed (toEucl1 (f_w (h_w x))))) ≤
      sInf {r : ℝ | ∃ f' ∈ F', r = expPMF P (fun x ↦ InformationTheory.discreteKLDiv
        (simplexEmbed (f' (h_s x))) (simplexEmbed (toEucl1 (f_w (h_w x)))))} + δ := by
    rw [hset]
    simpa only [liftF, hkl] using happrox
  have hres := hδ (liftF f_s) ⟨f_s, hf_s, rfl⟩ happrox'
  simpa only [liftF, hkl, hxe] using hres

/-- Exact-minimizer (`ε = 0`) Binary Cross-Entropy Misfit-Gain Inequality when `f_s ∈ F` attains
the minimum expected KL divergence to `f_w ∘ h_w`. -/
theorem crossEntropy_misfit_gain_exact {X : Type*} [Fintype X] {d_s d_w : ℕ}
    (P : PMF X)
    (h_s : X → EuclideanSpace ℝ (Fin d_s)) (h_w : X → EuclideanSpace ℝ (Fin d_w))
    (f_w : EuclideanSpace ℝ (Fin d_w) → ℝ) (hf_w : ∀ v, f_w v ∈ Ioo (0 : ℝ) 1)
    (g : X → ℝ) (hg : ∀ x, g x ∈ Ioo (0 : ℝ) 1)
    (F : Set (EuclideanSpace ℝ (Fin d_s) → ℝ))
    (hF_mem : ∀ f ∈ F, ∀ v, f v ∈ Ioo (0 : ℝ) 1)
    (hreal : ∃ f_star ∈ F, g = f_star ∘ h_s)
    (hF_conv : Convex ℝ F)
    {f_s : EuclideanSpace ℝ (Fin d_s) → ℝ}
    (hf_s : f_s ∈ F)
    (hf_s_min : ∀ f ∈ F,
      expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f_s (h_s x)) (f_w (h_w x))) ≤
        expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f (h_s x)) (f_w (h_w x)))) :
    expPMF P (fun x ↦ binCrossEntropy (g x) (f_s (h_s x))) ≤
      expPMF P (fun x ↦ binCrossEntropy (g x) (f_w (h_w x))) -
        expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f_s (h_s x)) (f_w (h_w x))) := by
  let liftF : (EuclideanSpace ℝ (Fin d_s) → ℝ) →
      (EuclideanSpace ℝ (Fin d_s) → EuclideanSpace ℝ (Fin 1)) := fun f v ↦ toEucl1 (f v)
  let F' : Set (EuclideanSpace ℝ (Fin d_s) → EuclideanSpace ℝ (Fin 1)) := liftF '' F
  have hF'_mem : ∀ f' ∈ F', ∀ v, f' v ∈ interior (TauCeti.fullSimplex 1) := by
    rintro _ ⟨f, hf, rfl⟩ v
    exact toEucl1_mem_interior_fullSimplex_iff.mpr (hF_mem f hf v)
  have hF'_conv : Convex ℝ F' := by
    rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ a b ha hb hab
    refine ⟨a • f₁ + b • f₂, hF_conv hf₁ hf₂ ha hb hab, ?_⟩
    ext v i
    simp [liftF, toEucl1]
  obtain ⟨f_star, hf_starF, hg_eq⟩ := hreal
  have hreal' : ∃ f_star' ∈ F', (fun x ↦ toEucl1 (g x)) = f_star' ∘ h_s :=
    ⟨liftF f_star, ⟨f_star, hf_starF, rfl⟩, by ext x i; simp [hg_eq, liftF]⟩
  have hmin' : ∀ f' ∈ F',
      expBregman P (negEntropyGen (m := 1)) (liftF f_s ∘ h_s) ((fun v ↦ toEucl1 (f_w v)) ∘ h_w) ≤
        expBregman P (negEntropyGen (m := 1)) (f' ∘ h_s) ((fun v ↦ toEucl1 (f_w v)) ∘ h_w) := by
    rintro _ ⟨f, hf, rfl⟩
    change expBregman P (negEntropyGen (m := 1)) (fun x ↦ toEucl1 (f_s (h_s x)))
        (fun x ↦ toEucl1 (f_w (h_w x))) ≤
      expBregman P (negEntropyGen (m := 1)) (fun x ↦ toEucl1 (f (h_s x)))
        (fun x ↦ toEucl1 (f_w (h_w x)))
    rw [expBregman_negEntropyGen_toEucl1 P (fun x ↦ hF_mem f_s hf_s (h_s x))
        (fun x ↦ hf_w (h_w x)),
      expBregman_negEntropyGen_toEucl1 P (fun x ↦ hF_mem f hf (h_s x)) (fun x ↦ hf_w (h_w x))]
    exact hf_s_min f hf
  have hres := bregman_misfit_gain_of_isMin P (negEntropyGen (m := 1))
    (interior (TauCeti.fullSimplex 1)) isOpen_interior (contDiffOn_negEntropyGen 1)
    h_s h_w (fun v ↦ toEucl1 (f_w v)) (fun v ↦ toEucl1_mem_interior_fullSimplex_iff.mpr (hf_w v))
    (fun x ↦ toEucl1 (g x)) F' hF'_mem hreal' hF'_conv ⟨f_s, hf_s, rfl⟩ hmin'
  change expBregman P (negEntropyGen (m := 1)) (fun x ↦ toEucl1 (g x))
      (fun x ↦ toEucl1 (f_s (h_s x))) ≤
    expBregman P (negEntropyGen (m := 1)) (fun x ↦ toEucl1 (g x)) (fun x ↦ toEucl1 (f_w (h_w x))) -
      expBregman P (negEntropyGen (m := 1)) (fun x ↦ toEucl1 (f_s (h_s x)))
        (fun x ↦ toEucl1 (f_w (h_w x))) at hres
  rw [expBregman_negEntropyGen_toEucl1 P hg (fun x ↦ hF_mem f_s hf_s (h_s x)),
    expBregman_negEntropyGen_toEucl1 P hg (fun x ↦ hf_w (h_w x)),
    expBregman_negEntropyGen_toEucl1 P (fun x ↦ hF_mem f_s hf_s (h_s x)) (fun x ↦ hf_w (h_w x))]
    at hres
  have hxe : ∀ v : X → ℝ, (∀ x, v x ∈ Ioo (0 : ℝ) 1) →
      expPMF P (fun x ↦ binCrossEntropy (g x) (v x)) =
        expPMF P (fun x ↦ InformationTheory.binaryKLDiv (g x) (v x)) +
          expPMF P (fun x ↦ Real.binEntropy (g x)) := by
    intro v hv
    rw [← expPMF_add]
    congr 1
    ext x
    exact binCrossEntropy_eq_binaryKLDiv_add_binEntropy (hg x).1 (hg x).2 (hv x).1 (hv x).2
  rw [hxe (fun x ↦ f_s (h_s x)) (fun x ↦ hF_mem f_s hf_s (h_s x)),
    hxe (fun x ↦ f_w (h_w x)) (fun x ↦ hf_w (h_w x))]
  linarith

/-- Unique existence of the realized minimizer in `F ∘ h_s` for expected binary KL divergence
to `f_w ∘ h_w` when `F ∘ h_s` is nonempty, convex, and closed (`arxiv/main-result.tex:57`). -/
theorem existsUnique_crossEntropy_minimizer_of_isClosed {X : Type*} [Fintype X] {d_s d_w : ℕ}
    (P : PMF X) (hP : ∀ x, P x ≠ 0)
    (h_s : X → EuclideanSpace ℝ (Fin d_s)) (h_w : X → EuclideanSpace ℝ (Fin d_w))
    (f_w : EuclideanSpace ℝ (Fin d_w) → ℝ) (hf_w : ∀ v, f_w v ∈ Ioo (0 : ℝ) 1)
    (F : Set (EuclideanSpace ℝ (Fin d_s) → ℝ)) (hF_ne : F.Nonempty)
    (hF_mem : ∀ f ∈ F, ∀ v, f v ∈ Ioo (0 : ℝ) 1)
    (hF_conv : Convex ℝ F)
    (hF_closed : IsClosed ((fun f ↦ f ∘ h_s) '' F)) :
    ∃! u : X → ℝ, u ∈ (fun f ↦ f ∘ h_s) '' F ∧ ∀ v ∈ (fun f ↦ f ∘ h_s) '' F,
      expPMF P (fun x ↦ InformationTheory.binaryKLDiv (u x) (f_w (h_w x))) ≤
        expPMF P (fun x ↦ InformationTheory.binaryKLDiv (v x) (f_w (h_w x))) := by
  let S : Set (X → ℝ) := (fun f ↦ f ∘ h_s) '' F
  let W : Set (X → EuclideanSpace ℝ (Fin 1)) := {w | (fun x ↦ w x 0) ∈ S}
  have hw_eq : ∀ w : X → EuclideanSpace ℝ (Fin 1), (fun x ↦ toEucl1 (w x 0)) = w := fun w ↦ by
    ext x i
    fin_cases i
    rfl
  have hW_sub : W ⊆ {w | ∀ x, w x ∈ interior (TauCeti.fullSimplex 1)} := by
    rintro w ⟨f, hf, hfeq⟩ x
    have hmem : w x 0 = f (h_s x) := (congrFun hfeq x).symm
    have hto : w x = toEucl1 (w x 0) := (congrFun (hw_eq w) x).symm
    rw [hto, hmem]
    exact toEucl1_mem_interior_fullSimplex_iff.mpr (hF_mem f hf (h_s x))
  have hW_ne : W.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := hF_ne
    exact ⟨fun x ↦ toEucl1 (f₀ (h_s x)), f₀, hf₀, rfl⟩
  have hW_closed : IsClosed W := by
    have hcont : Continuous (fun w : X → EuclideanSpace ℝ (Fin 1) ↦ fun x ↦ w x 0) :=
      continuous_pi fun x ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp (continuous_apply x)
    exact hF_closed.preimage hcont
  have hW_conv : Convex ℝ W := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    exact (convex_comp_image hF_conv h_s) hw₁ hw₂ ha hb hab
  have hz : ∀ x, (fun x ↦ toEucl1 (f_w (h_w x))) x ∈ interior (TauCeti.fullSimplex 1) :=
    fun x ↦ toEucl1_mem_interior_fullSimplex_iff.mpr (hf_w (h_w x))
  obtain ⟨p, hp, hp_uniq⟩ := existsUnique_expBregmanProjection P hP isOpen_interior
    (TauCeti.convex_fullSimplex 1).interior (strictConvexOn_negEntropyGen 1)
    (contDiffOn_negEntropyGen 1) hW_sub hW_ne hW_closed hW_conv hz
  have ⟨hp_W, hp_min⟩ := isExpBregmanProjection_iff.mp hp
  have hw_exp : ∀ w ∈ W,
      expBregman P (negEntropyGen (m := 1)) w (fun x ↦ toEucl1 (f_w (h_w x))) =
        expPMF P (fun x ↦ InformationTheory.binaryKLDiv (w x 0) (f_w (h_w x))) := by
    intro w hw
    have hu_ioo : ∀ x, w x 0 ∈ Ioo (0 : ℝ) 1 := fun x ↦
      toEucl1_mem_interior_fullSimplex_iff.mp
        (by simpa only [congrFun (hw_eq w) x] using hW_sub hw x)
    calc expBregman P (negEntropyGen (m := 1)) w (fun x ↦ toEucl1 (f_w (h_w x)))
        = expBregman P (negEntropyGen (m := 1)) (fun x ↦ toEucl1 (w x 0))
            (fun x ↦ toEucl1 (f_w (h_w x))) := by rw [hw_eq w]
      _ = expPMF P (fun x ↦ InformationTheory.binaryKLDiv (w x 0) (f_w (h_w x))) :=
          expBregman_negEntropyGen_toEucl1 P hu_ioo (fun x ↦ hf_w (h_w x))
  refine ⟨fun x ↦ p x 0, ⟨hp_W, fun v hv ↦ ?_⟩, fun v ⟨hvS, hv_min⟩ ↦ ?_⟩
  · let wv : X → EuclideanSpace ℝ (Fin 1) := fun x ↦ toEucl1 (v x)
    have hwv : wv ∈ W := hv
    have hle := hp_min wv hwv
    rw [hw_exp p hp_W, hw_exp wv hwv] at hle
    exact hle
  · let wv : X → EuclideanSpace ℝ (Fin 1) := fun x ↦ toEucl1 (v x)
    have hwv : wv ∈ W := hvS
    have hwv_proj : IsExpBregmanProjection P (negEntropyGen (m := 1)) W
        (fun x ↦ toEucl1 (f_w (h_w x))) wv := by
      rw [isExpBregmanProjection_iff]
      refine ⟨hwv, fun w hw ↦ ?_⟩
      rw [hw_exp wv hwv, hw_exp w hw]
      exact hv_min (fun x ↦ w x 0) hw
    have hpeq : wv = p := hp_uniq wv hwv_proj
    ext x
    exact congrFun (congrArg (fun q : X → EuclideanSpace ℝ (Fin 1) ↦ fun y ↦ q y 0) hpeq) x

/-- Exact (`ε = 0`) Binary Cross-Entropy Misfit-Gain Inequality when `(fun f ↦ f ∘ h_s) '' F`
is closed (`arxiv/main-result.tex:57`): a KL minimizer `f_s ∈ F` exists, any two minimizers agree
on `h_s`, and `f_s` satisfies the exact inequality. -/
theorem crossEntropy_misfit_gain_exact_of_isClosed {X : Type*} [Fintype X] {d_s d_w : ℕ}
    (P : PMF X) (hP : ∀ x, P x ≠ 0)
    (h_s : X → EuclideanSpace ℝ (Fin d_s)) (h_w : X → EuclideanSpace ℝ (Fin d_w))
    (f_w : EuclideanSpace ℝ (Fin d_w) → ℝ) (hf_w : ∀ v, f_w v ∈ Ioo (0 : ℝ) 1)
    (g : X → ℝ) (hg : ∀ x, g x ∈ Ioo (0 : ℝ) 1)
    (F : Set (EuclideanSpace ℝ (Fin d_s) → ℝ))
    (hF_mem : ∀ f ∈ F, ∀ v, f v ∈ Ioo (0 : ℝ) 1)
    (hreal : ∃ f_star ∈ F, g = f_star ∘ h_s)
    (hF_conv : Convex ℝ F)
    (hF_closed : IsClosed ((fun f ↦ f ∘ h_s) '' F)) :
    ∃ f_s ∈ F,
      (∀ f ∈ F,
        expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f_s (h_s x)) (f_w (h_w x))) ≤
          expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f (h_s x)) (f_w (h_w x)))) ∧
      (∀ f ∈ F,
        expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f (h_s x)) (f_w (h_w x))) ≤
          expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f_s (h_s x)) (f_w (h_w x))) →
        f ∘ h_s = f_s ∘ h_s) ∧
      expPMF P (fun x ↦ binCrossEntropy (g x) (f_s (h_s x))) ≤
        expPMF P (fun x ↦ binCrossEntropy (g x) (f_w (h_w x))) -
          expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f_s (h_s x)) (f_w (h_w x))) := by
  obtain ⟨f_star, hf_star, hg_eq⟩ := hreal
  obtain ⟨u_star, ⟨⟨f_s, hf_s, rfl⟩, hu_min⟩, hu_uniq⟩ :=
    existsUnique_crossEntropy_minimizer_of_isClosed P hP h_s h_w f_w hf_w F ⟨f_star, hf_star⟩
      hF_mem hF_conv hF_closed
  have hf_s_min : ∀ f ∈ F,
      expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f_s (h_s x)) (f_w (h_w x))) ≤
        expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f (h_s x)) (f_w (h_w x))) := fun f hf ↦ by
    simpa only [Function.comp_apply] using hu_min (f ∘ h_s) ⟨f, hf, rfl⟩
  refine ⟨f_s, hf_s, hf_s_min, fun f hf hf_le ↦ ?_,
    crossEntropy_misfit_gain_exact P h_s h_w f_w hf_w g hg F hF_mem ⟨f_star, hf_star, hg_eq⟩
      hF_conv hf_s hf_s_min⟩
  have hf_min : ∀ v ∈ (fun f' ↦ f' ∘ h_s) '' F,
      expPMF P (fun x ↦ InformationTheory.binaryKLDiv ((f ∘ h_s) x) (f_w (h_w x))) ≤
        expPMF P (fun x ↦ InformationTheory.binaryKLDiv (v x) (f_w (h_w x))) := by
    rintro _ ⟨f', hf', rfl⟩
    exact le_trans hf_le (hf_s_min f' hf')
  exact hu_uniq (f ∘ h_s) ⟨⟨f, hf, rfl⟩, hf_min⟩

end ConvexClassificationCorollaries

end Papers.arxiv_2501_19105

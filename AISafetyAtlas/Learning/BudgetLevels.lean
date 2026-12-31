module

public import AISafetyAtlas.Learning.StepwiseSimplification

import all AISafetyAtlas.Learning.StepwiseSimplification
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# The errors over all budgets, without symmetry

A state goes through independent random linear steps with known laws, and after each step it is projected on at most `m` directions. For one budget `m`,
`AISafetyAtlas.Learning.StepwiseSimplification` has a mean squared error of at most `1 / (m + 1)` of the scale. Over all budgets these bounds add up to infinity, as they do for sampling.
Here the errors themselves are shown to add up to at most `4` times the scale, for any number of steps and any laws.

* `exists_simplifications` -- **for any independent steps, the errors over all budgets add up to at most `4` times the scale.** Each error is also at most `1 / (m + 1)` of the scale, and it is `0`
  once `m` is the length of the state.
* `exists_product_estimates_of_bound` -- the same for the mean over all inputs of a product of independent random functions.
* `exists_product_estimates` -- the same with the mean of the squared product as the scale.

## Why it holds

With symmetry one basis fits all steps, and a larger budget keeps more. Without symmetry this can fail for the projections that are best for each budget alone. So the budgets are put into levels
`j = 0, 1, …`. Level `j` keeps what level `j - 1` keeps, and `2 ^ j` further directions: those that the `2 ^ j` largest weights of the later steps need (`exists_tell`). What level `j` drops has then no part
in these directions, so it costs at most the mean of the weights that come after them. These costs are paid out of one account for all levels and all steps (`account`), which starts with the scale. The
factor `4` is the price of the levels: `2 ^ (j + 1)` budgets use level `j`, and at least `2 ^ j / 2` weights pay for it.

What a level keeps is first only a mixture of projections (`Held`), as the parts of two levels come from two projections. For a cost that is linear in what is kept, one projection does
at least as well as the mixture (`exists_real`).

## Scope

* As in `StepwiseSimplification`: the errors are means over the draw of the steps, whose laws are known, and a budget counts the directions that are kept, not the time. The projections are shown to exist.
* The projections are in general not orthogonal, and depend on the start and on the laws of all steps.
* It is open here whether `4` can be replaced by `1`, or by the scale less the mean square of the answer. With symmetry the sum is at most the error of one sample
  (`AISafetyAtlas.Learning.ErrorOverAllBudgets`).

## Provenance

The sum of the errors over all budgets as a measure is that of A. Basu and others, "Outperforming Monte Carlo in the average case using mechanistic estimators" (Alignment Research Center, 2026).
Their Theorem 5.1 bounds it for random formulas, and their Theorem 1.1 for one step between two parties with any laws, where a budget counts bits that are sent. The statement here, for many steps without
symmetry, is not in it; its proof was found for the atlas.
-/

namespace AISafetyAtlas.Learning.BudgetLevels

open AISafetyAtlas.Learning.StepwiseSimplification MeasureTheory ProbabilityTheory Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The largest entries -/

/-- The sets of the `l` largest entries. -/
private theorem exists_top (d : ι → ℝ) : ∃ T : ℕ → Finset ι, T 0 = ∅ ∧ (∀ l, #(T l) ≤ l) ∧ (∀ l l', l ≤ l' → T l ⊆ T l') ∧
    ∀ l, ∀ i ∉ T l, #(T l) = l ∧ ∀ j ∈ T l, d i ≤ d j := by
  let e := Fintype.equivFin ι
  let f : Fin (Fintype.card ι) → ℝ := fun k => -d (e.symm k)
  let pos : ι ≃ Fin (Fintype.card ι) := e.trans (Tuple.sort f).symm
  have mono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  have val (i : ι) : d i = -(f ∘ Tuple.sort f) (pos i) := by simp [f, pos]
  have cT (l : ℕ) : #(univ.filter fun i => (pos i : ℕ) < l) = min l (Fintype.card ι) := by
    rw [← card_map pos.toEmbedding]
    have : (univ.filter fun i => (pos i : ℕ) < l).map pos.toEmbedding = univ.filter fun k : Fin (Fintype.card ι) => (k : ℕ) < l := by
      ext k; simp only [mem_map_equiv, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
    rw [this, Fin.card_filter_val_lt, min_comm]
  refine ⟨fun l => univ.filter fun i => (pos i : ℕ) < l, by simp, fun l => (cT l).le.trans (min_le_left _ _), fun l l' h i hi => ?_, fun l i hi => ⟨?_, fun j hj => ?_⟩⟩
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢; omega
  · simp only [mem_filter, mem_univ, true_and, not_lt] at hi
    have := (pos i).2
    rw [cT, min_eq_left]; omega
  · simp only [mem_filter, mem_univ, true_and, not_lt] at hi hj
    rw [val i, val j]
    exact neg_le_neg (mono (Fin.le_def.2 (by omega)))

/-- A sum with weights in `[0, t]` that add up to at most `t l` is at most `t` times the sum of the `l` largest entries. -/
private theorem sum_mul_le_top {d : ι → ℝ} (d0 : ∀ i, 0 ≤ d i) {T : Finset ι} {l : ℕ} (hT : ∀ i ∉ T, #T = l ∧ ∀ j ∈ T, d i ≤ d j) {q : ι → ℝ} {t : ℝ}
    (q0 : ∀ i, 0 ≤ q i) (q1 : ∀ i, q i ≤ t) (qs : ∑ i, q i ≤ t * l) : ∑ i, q i * d i ≤ t * ∑ i ∈ T, d i := by
  classical
  by_cases hf : ∀ i, i ∈ T
  · rw [show T = univ from eq_univ_iff_forall.2 hf, mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (q1 i) (d0 i)
  · push Not at hf
    obtain ⟨i0, h0⟩ := hf
    obtain ⟨m, hm, hmax⟩ := exists_max_image (univ.filter fun i => i ∉ T) d ⟨i0, by simp [h0]⟩
    have hmT : m ∉ T := (mem_filter.1 hm).2
    have cT := (hT m hmT).1
    have a : ∑ i, q i * (d i - d m) ≤ ∑ i ∈ T, t * (d i - d m) := by
      rw [← sum_filter_add_sum_filter_not univ (· ∈ T)]
      have h1 : ∑ i ∈ univ.filter (· ∈ T), q i * (d i - d m) ≤ ∑ i ∈ T, t * (d i - d m) := by
        rw [filter_mem_eq_inter, univ_inter]
        exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (q1 i) (sub_nonneg.2 ((hT m hmT).2 i hi))
      have h2 : ∑ i ∈ univ.filter (· ∉ T), q i * (d i - d m) ≤ 0 :=
        sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (q0 i) (sub_nonpos.2 (hmax i hi))
      linarith
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul, cT] at a
    nlinarith [mul_le_mul_of_nonneg_right qs (d0 m)]

/-! ### Matrices -/

private theorem symm_of {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : Mᵀ = M := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.1

private theorem exists_root {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : ∃ B : Matrix ι ι ℝ, M = Bᵀ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hM.nonneg
  exact ⟨B, by rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hB⟩

private theorem conj {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (F : Matrix ι ι ℝ) : (F * M * Fᵀ).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hM.mul_mul_conjTranspose_same F

private theorem conj' {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (F : Matrix ι ι ℝ) : (Fᵀ * M * F).PosSemidef := by
  simpa using conj hM Fᵀ

private theorem trace_mul_nonneg {M N : Matrix ι ι ℝ} (hM : M.PosSemidef) (hN : N.PosSemidef) : 0 ≤ (M * N).trace := by
  obtain ⟨B, rfl⟩ := exists_root hN
  rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact (conj hM B).trace_nonneg

/-- Turn a symmetric matrix into a diagonal one. -/
private theorem exists_diagonal {M : Matrix ι ι ℝ} (hM : Mᵀ = M) : ∃ (U : Matrix ι ι ℝ) (d : ι → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ M = U * diagonal d * Uᵀ ∧ Uᵀ * M * U = diagonal d := by
  have hH : M.IsHermitian := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have u1 : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have u2 : U * Uᵀ = 1 := mul_eq_one_comm.1 u1
  have e : M = U * diagonal hH.eigenvalues * Uᵀ := by
    have := hH.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def, conjTranspose_eq_transpose_of_trivial] using this
  refine ⟨U, hH.eigenvalues, u1, u2, e, ?_⟩
  calc Uᵀ * M * U = Uᵀ * (U * diagonal hH.eigenvalues * Uᵀ) * U := by rw [← e]
    _ = (Uᵀ * U) * diagonal hH.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [u1, Matrix.one_mul, Matrix.mul_one]

private theorem trace_conj {U : Matrix ι ι ℝ} (u : U * Uᵀ = 1) (M : Matrix ι ι ℝ) : (Uᵀ * M * U).trace = M.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, u, Matrix.one_mul]

private theorem trace_diagonal_mul (d : ι → ℝ) (M : Matrix ι ι ℝ) : (diagonal d * M).trace = ∑ i, M i i * d i := by
  simp [trace, Matrix.diag, diagonal_mul, mul_comm]

/-- The projections on the `l` main directions of `W`, and the sums `κ l` of its `l` largest eigenvalues. -/
private theorem exists_main {W : Matrix ι ι ℝ} (hW : W.PosSemidef) : ∃ (E : ℕ → Matrix ι ι ℝ) (κ : ℕ → ℝ), κ 0 = 0 ∧ Monotone κ ∧ (∀ l, κ l ≤ W.trace) ∧
    (∀ l, (E l)ᵀ = E l ∧ E l * E l = E l ∧ (E l).rank ≤ l ∧ (E l).trace ≤ l ∧ (E l).PosSemidef ∧ (1 - E l).PosSemidef ∧ (E l * W).trace = κ l) ∧
    (∀ (l : ℕ) (t : ℝ) (G : Matrix ι ι ℝ), G.PosSemidef → (t • 1 - G).PosSemidef → G.trace ≤ t * l → (G * W).trace ≤ t * κ l) ∧
    ∀ (p q : ℕ) (R : Matrix ι ι ℝ), q ≤ p → R.PosSemidef → R * E p = 0 → ((p : ℝ) - q) * (W * R).trace ≤ (κ p - κ q) * R.trace := by
  obtain ⟨U, d, u1, u2, e, e'⟩ := exists_diagonal (symm_of hW)
  have d0 (i) : 0 ≤ d i := by
    have := (conj' hW U).diag_nonneg (i := i)
    rwa [e', diagonal_apply_eq] at this
  obtain ⟨T, T0, Tc, Tm, Tt⟩ := exists_top d
  let g (l : ℕ) : ι → ℝ := fun i => if i ∈ T l then 1 else 0
  let E (l : ℕ) : Matrix ι ι ℝ := U * diagonal (g l) * Uᵀ
  have UE (l) (M : Matrix ι ι ℝ) : (E l * M).trace = ∑ i, (Uᵀ * M * U) i i * g l i := by
    rw [← trace_diagonal_mul, ← trace_conj u2 (E l * M)]; congr 1
    calc Uᵀ * (E l * M) * U = (Uᵀ * U) * diagonal (g l) * (Uᵀ * M * U) := by simp only [E, Matrix.mul_assoc]
      _ = _ := by rw [u1, Matrix.one_mul]
  have UW (M : Matrix ι ι ℝ) : (W * M).trace = ∑ i, (Uᵀ * M * U) i i * d i := by
    rw [← trace_diagonal_mul, ← trace_conj u2 (W * M)]; congr 1
    calc Uᵀ * (W * M) * U = Uᵀ * W * (U * Uᵀ) * M * U := by rw [u2]; simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = (Uᵀ * W * U) * (Uᵀ * M * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [e']
  have tU (M : Matrix ι ι ℝ) : M.trace = ∑ i, (Uᵀ * M * U) i i := by rw [← trace_conj u2 M]; rfl
  let κ (l : ℕ) : ℝ := ∑ i ∈ T l, d i
  have gg (l) : diagonal (g l) * diagonal (g l) = diagonal (g l) := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; simp only [g]; split_ifs <;> simp
  have psd (h : ι → ℝ) (h0 : ∀ i, 0 ≤ h i) : (U * diagonal h * Uᵀ).PosSemidef := conj (PosSemidef.diagonal h0) U
  refine ⟨E, κ, by simp [κ, T0], fun l l' h => sum_le_sum_of_subset_of_nonneg (Tm l l' h) fun i _ _ => d0 i, fun l => ?_, fun l => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [show W.trace = ∑ i, d i by rw [tU, e']; simp]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => d0 i
  · simp only [E, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  · calc E l * E l = U * diagonal (g l) * (Uᵀ * U) * diagonal (g l) * Uᵀ := by simp only [E, Matrix.mul_assoc]
      _ = U * (diagonal (g l) * diagonal (g l)) * Uᵀ := by rw [u1, Matrix.mul_one, Matrix.mul_assoc U]
      _ = _ := by rw [gg]
  · refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    rw [rank_diagonal, Fintype.card_subtype]
    refine le_trans (card_le_card fun i => ?_) (Tc l)
    simp [g]
  · have := UE l 1
    rw [Matrix.mul_one] at this
    rw [this, Matrix.mul_one, u1]
    simp only [one_apply_eq, one_mul, g, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Tc l
  · exact psd _ fun i => by simp only [g]; split_ifs <;> norm_num
  · have : 1 - E l = U * diagonal (fun i => 1 - g l i) * Uᵀ := by
      have : diagonal (fun i => 1 - g l i) = 1 - diagonal (g l) := by rw [← diagonal_one, diagonal_sub]
      rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, u2]
    rw [this]; exact psd _ fun i => by simp only [g]; split_ifs <;> norm_num
  · rw [UE, e']; simp [g, κ, sum_ite_mem]
  · intro l t G hG hG' ht
    rw [trace_mul_comm, UW]
    refine sum_mul_le_top d0 (Tt l) (fun i => (conj' hG U).diag_nonneg) (fun i => ?_) (by rwa [← tU])
    have := (conj' hG' U).diag_nonneg (i := i)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, u1] at this
    simpa using this
  · intro p q R hqp hR hRE
    rw [UW, tU, mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have r0 : 0 ≤ (Uᵀ * R * U) i i := (conj' hR U).diag_nonneg
    by_cases hi : i ∈ T p
    · have z : (Uᵀ * R * U) * diagonal (g p) = 0 := by
        calc (Uᵀ * R * U) * diagonal (g p) = Uᵀ * (R * (U * diagonal (g p) * Uᵀ)) * U := by
              simp only [Matrix.mul_assoc]; rw [u1, Matrix.mul_one]
          _ = 0 := by rw [show U * diagonal (g p) * Uᵀ = E p from rfl, hRE]; simp
      have := congrFun (congrFun z i) i
      rw [mul_diagonal] at this
      simp only [g, hi, if_true, mul_one, Matrix.zero_apply] at this
      rw [this]; simp
    · have hq : i ∉ T q := fun h => hi (Tm q p hqp h)
      have c : ((p : ℝ) - q) * d i ≤ κ p - κ q := by
        have s : κ p - κ q = ∑ j ∈ T p \ T q, d j := by simp only [κ]; rw [← sum_sdiff (Tm q p hqp)]; ring
        have n : (#(T p \ T q) : ℝ) = p - q := by
          rw [card_sdiff_of_subset (Tm q p hqp), (Tt p i hi).1, (Tt q i hq).1, Nat.cast_sub hqp]
        rw [s, ← n, ← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun j hj => (Tt p i hi).2 j (mem_sdiff.1 hj).1
      nlinarith

/-- An inverse on the range. -/
private theorem exists_inverse {S : Matrix ι ι ℝ} (hS : S.PosSemidef) : ∃ X : Matrix ι ι ℝ, Xᵀ = X ∧ X * S * X = X ∧ X * S = S * X ∧ S * X * S = S := by
  obtain ⟨U, d, u1, u2, e, e'⟩ := exists_diagonal (symm_of hS)
  let g : ι → ℝ := fun i => (d i)⁻¹
  have m (a b : ι → ℝ) : (U * diagonal a * Uᵀ) * (U * diagonal b * Uᵀ) = U * diagonal (fun i => a i * b i) * Uᵀ := by
    calc _ = U * diagonal a * (Uᵀ * U) * diagonal b * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [u1, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
  refine ⟨U * diagonal g * Uᵀ, by simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc], ?_, ?_, ?_⟩
  · rw [e, m, m]; congr 3; funext i; simp only [g]; by_cases h : d i = 0 <;> simp [h]
  · rw [e, m, m]; congr 3; funext i; ring
  · rw [e, m, m]; congr 3; funext i; simp only [g]; by_cases h : d i = 0 <;> simp [h]

private theorem mul_eq_zero_of_conj {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {F : Matrix ι ι ℝ} (h : Fᵀ * M * F = 0) : M * F = 0 := by
  obtain ⟨B, rfl⟩ := exists_root hM
  have : (B * F)ᴴ * (B * F) = 0 := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, ← h]; simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc, conjTranspose_mul_self_eq_zero.1 this, Matrix.mul_zero]

/-- What `0 ≤ Y ≤ S` kills, if `S` does. -/
private theorem mul_eq_zero_of_le {S Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) (hS : (S - Y).PosSemidef) {F : Matrix ι ι ℝ} (h : S * F = 0) : Y * F = 0 := by
  refine mul_eq_zero_of_conj hY ?_
  have a := conj' hY F
  have b := conj' hS F
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ S, h, Matrix.mul_zero, zero_sub] at b
  have t : (Fᵀ * Y * F).trace = 0 := le_antisymm (by have := b.trace_nonneg; rw [trace_neg] at this; linarith) a.trace_nonneg
  exact a.trace_eq_zero_iff.1 t

/-- Keep what the directions of `E` tell. What is dropped has no part in them. -/
private theorem exists_tell {S E : Matrix ι ι ℝ} (hS : S.PosSemidef) (hE : Eᵀ = E) : ∃ P : Matrix ι ι ℝ, P * P = P ∧ P.rank ≤ E.rank ∧ P * S = S * Pᵀ ∧ (1 - P) * S * E = 0 := by
  have hC : (E * S * E).PosSemidef := by have := conj' hS E; rwa [hE] at this
  obtain ⟨X, x1, x2, x3, x4⟩ := exists_inverse hC
  have k : S * (E * (1 - X * (E * S * E))) = 0 := by
    refine mul_eq_zero_of_conj hS ?_
    rw [transpose_mul, hE]
    calc _ = (1 - X * (E * S * E))ᵀ * ((E * S * E) * (1 - X * (E * S * E))) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc _ X, x4, sub_self, Matrix.mul_zero]
  refine ⟨S * E * X * E, ?_, ?_, ?_, ?_⟩
  · calc _ = S * E * (X * (E * S * E) * X) * E := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [x2]
  · exact rank_mul_le_right _ _
  · simp only [transpose_mul, hE, x1, symm_of hS, Matrix.mul_assoc]
  · have : (1 - S * E * X * E) * S * E = S * (E * (1 - X * (E * S * E))) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [this, k]

private theorem fit_posSemidef {S P : Matrix ι ι ℝ} (hS : S.PosSemidef) (h1 : P * P = P) (h2 : P * S = S * Pᵀ) : (P * S).PosSemidef ∧ (S - P * S).PosSemidef := by
  have a : P * S * Pᵀ = P * S := by rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, h1]
  refine ⟨by have := conj hS P; rwa [a] at this, ?_⟩
  have := conj hS (1 - P)
  rwa [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, a, ← h2, sub_self, sub_zero] at this

private theorem trace_le_rank {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (h1 : (1 - M).PosSemidef) : M.trace ≤ M.rank := by
  obtain ⟨U, d, u1, u2, e, e'⟩ := exists_diagonal (symm_of hM)
  have d1 (i) : d i ≤ 1 := by
    have := (conj' h1 U).diag_nonneg (i := i)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, u1, e'] at this
    simpa using this
  have r : (diagonal d).rank ≤ M.rank := by rw [← e']; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  rw [rank_diagonal, Fintype.card_subtype] at r
  rw [← trace_conj u2, e', trace_diagonal]
  calc ∑ i, d i ≤ ∑ i, if d i ≠ 0 then (1 : ℝ) else 0 := sum_le_sum fun i _ => by split_ifs with h; exacts [d1 i, (not_not.1 h).le]
    _ = (#(univ.filter fun i => d i ≠ 0) : ℝ) := by rw [sum_boole]
    _ ≤ _ := by exact_mod_cast r

/-! ### Mixtures of projections -/

/-- `Y` is a part of the second moments `S` that a mixture of projections of rank at most `r` can keep. -/
private def Held (r : ℕ) (S Y : Matrix ι ι ℝ) : Prop :=
  Y.PosSemidef ∧ (S - Y).PosSemidef ∧ ∀ F : Matrix ι ι ℝ, (1 - F * S * Fᵀ).PosSemidef → (F * Y * Fᵀ).trace ≤ r

private theorem Held.mono {r : ℕ} {S S' Y : Matrix ι ι ℝ} (h : Held r S Y) (hS : (S' - S).PosSemidef) : Held r S' Y := by
  refine ⟨h.1, by simpa using hS.add h.2.1, fun F hF => h.2.2 F ?_⟩
  have := hF.add (conj hS F)
  rwa [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel] at this

private theorem Held.add {r r' : ℕ} {S Y Z : Matrix ι ι ℝ} (h : Held r S Y) (h' : Held r' (S - Y) Z) : Held (r + r') S (Y + Z) := by
  have h'' := h'.mono (S' := S) (by simpa using h.1)
  refine ⟨h.1.add h'.1, by simpa [sub_sub] using h'.2.1, fun F hF => ?_⟩
  rw [Matrix.mul_add, Matrix.add_mul, trace_add, Nat.cast_add]
  exact add_le_add (h.2.2 F hF) (h''.2.2 F hF)

private theorem held_of_fit {r : ℕ} {S P : Matrix ι ι ℝ} (hS : S.PosSemidef) (h1 : P * P = P) (h2 : P * S = S * Pᵀ) (hr : P.rank ≤ r) : Held r S (P * S) := by
  obtain ⟨a, b⟩ := fit_posSemidef hS h1 h2
  refine ⟨a, b, fun F hF => ?_⟩
  refine (trace_le_rank (conj a F) ?_).trans ?_
  · have := hF.add (conj b F)
    rwa [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel] at this
  · exact_mod_cast (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans hr))

/-- **One projection does as well as the mixture,** for any linear measure `C`. -/
private theorem Held.exists_fit {r : ℕ} {S Y : Matrix ι ι ℝ} (h : Held r S Y) (hS : S.PosSemidef) {C : Matrix ι ι ℝ} (hC : Cᵀ = C) :
    ∃ P : Matrix ι ι ℝ, P * P = P ∧ P.rank ≤ r ∧ P * S = S * Pᵀ ∧ (C * Y).trace ≤ (C * (P * S)).trace := by
  classical
  obtain ⟨B, hB⟩ := exists_root hS
  have hD : (B * C * Bᵀ)ᵀ = B * C * Bᵀ := by simp only [transpose_mul, transpose_transpose, hC, Matrix.mul_assoc]
  obtain ⟨U, d, u1, u2, e, e'⟩ := exists_diagonal hD
  obtain ⟨T, -, Tc, -, Tt⟩ := exists_top fun i => max (d i) 0
  let f : ι → ℝ := fun i => if 0 < d i then (d i)⁻¹ else 0
  let t : ι → ℝ := fun i => if i ∈ T r ∧ 0 < d i then (d i)⁻¹ else 0
  let F : Matrix ι ι ℝ := diagonal f * Uᵀ * B * C
  let X : Matrix ι ι ℝ := U * diagonal t * Uᵀ
  have Xt : Xᵀ = X := by simp only [X, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  have XD : X * (B * C * Bᵀ) = U * diagonal (fun i => t i * d i) * Uᵀ := by
    rw [e]; calc _ = U * diagonal t * (Uᵀ * U) * diagonal d * Uᵀ := by simp only [X, Matrix.mul_assoc]
      _ = _ := by rw [u1, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
  have DX : (B * C * Bᵀ) * X = X * (B * C * Bᵀ) := by
    have := congrArg transpose XD
    rw [transpose_mul, hD, Xt] at this
    rw [this, XD]; simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  have XDX : X * (B * C * Bᵀ) * X = X := by
    rw [XD]; calc _ = U * diagonal (fun i => t i * d i) * (Uᵀ * U) * diagonal t * Uᵀ := by simp only [X, Matrix.mul_assoc]
      _ = _ := by
        rw [u1, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]; simp only [X]; congr 3; funext i
        simp only [t]; split_ifs with h
        · have := h.2.ne'; field_simp
        · simp
  let P : Matrix ι ι ℝ := Bᵀ * X * B * C
  have hPS : P * S = Bᵀ * (X * (B * C * Bᵀ)) * B := by simp only [P, hB, Matrix.mul_assoc]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · calc P * P = Bᵀ * (X * (B * C * Bᵀ) * X) * B * C := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [XDX]
  · refine (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_))))
    rw [rank_diagonal, Fintype.card_subtype]
    refine le_trans (card_le_card fun i => ?_) (Tc r)
    simp only [t, mem_filter, mem_univ, true_and]; split_ifs with h
    · exact fun _ => h.1
    · simp
  · rw [hPS, ← DX]; simp only [P, hB, transpose_mul, transpose_transpose, hC, Xt, Matrix.mul_assoc]
  · have rhs : (C * (P * S)).trace = ∑ i ∈ T r, max (d i) 0 := by
      calc (C * (P * S)).trace = ((B * C * Bᵀ) * (X * (B * C * Bᵀ))).trace := by
            rw [hPS, trace_mul_comm C, trace_mul_comm (B * C * Bᵀ)]
            rw [show Bᵀ * (X * (B * C * Bᵀ)) * B * C = Bᵀ * (X * (B * C * Bᵀ) * B * C) by simp only [Matrix.mul_assoc], trace_mul_comm]
            simp only [Matrix.mul_assoc]
        _ = ∑ i, d i * (t i * d i) := by
            rw [XD]; nth_rw 1 [e]
            rw [show U * diagonal d * Uᵀ * (U * diagonal (fun i => t i * d i) * Uᵀ) = U * (diagonal d * (Uᵀ * U) * diagonal (fun i => t i * d i)) * Uᵀ by
              simp only [Matrix.mul_assoc], u1, Matrix.mul_one, diagonal_mul_diagonal, trace_mul_comm, ← Matrix.mul_assoc, u1, Matrix.one_mul, trace_diagonal]
        _ = _ := by
            rw [← sum_filter_add_sum_filter_not univ (· ∈ T r), filter_mem_eq_inter, univ_inter, sum_eq_zero (s := univ.filter (· ∉ T r)), add_zero]
            · refine sum_congr rfl fun i hi => ?_
              simp only [t, hi, true_and]; split_ifs with h
              · rw [max_eq_left h.le]; field_simp
              · rw [max_eq_right (not_lt.1 h)]; ring
            · intro i hi; simp [t, (mem_filter.1 hi).2]
    have FF (M : Matrix ι ι ℝ) : F * M * Fᵀ = diagonal f * (Uᵀ * (B * C * M * C * Bᵀ) * U) * diagonal f := by
      simp only [F, transpose_mul, transpose_transpose, diagonal_transpose, hC, Matrix.mul_assoc]
    have FS : F * S * Fᵀ = diagonal fun i => if 0 < d i then 1 else 0 := by
      rw [FF, hB, show B * C * (Bᵀ * B) * C * Bᵀ = (B * C * Bᵀ) * (U * Uᵀ) * (B * C * Bᵀ) by rw [u2]; simp only [Matrix.mul_assoc, Matrix.one_mul],
        show Uᵀ * ((B * C * Bᵀ) * (U * Uᵀ) * (B * C * Bᵀ)) * U = (Uᵀ * (B * C * Bᵀ) * U) * (Uᵀ * (B * C * Bᵀ) * U) by simp only [Matrix.mul_assoc], e',
        diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; funext i; simp only [f]; split_ifs with hd
      · have := hd.ne'; field_simp
      · simp
    have F1 : (1 - F * S * Fᵀ).PosSemidef := by
      rw [FS, ← diagonal_one, diagonal_sub]; exact PosSemidef.diagonal fun i => by simp only [Pi.zero_apply]; split_ifs <;> norm_num
    have q := h.2.2 F F1
    have q0 := conj h.1 F
    have q1 : (1 - F * Y * Fᵀ).PosSemidef := by
      have := F1.add (conj h.2.1 F)
      rwa [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel] at this
    have low : (C * Y).trace ≤ ∑ i, (F * Y * Fᵀ) i i * max (d i) 0 := by
      -- the range of `Y` lies in that of `S`
      obtain ⟨X', x1, -, x3, x4⟩ := exists_inverse hS
      have kS : S * (1 - X' * S) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, x4, sub_self]
      have kY := mul_eq_zero_of_le h.1 h.2.1 kS
      have Y1 : Y = Y * X' * S := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc] at kY; exact sub_eq_zero.1 kY
      have Y2 : Y = S * X' * Y := by
        have := congrArg transpose Y1
        rwa [transpose_mul, transpose_mul, symm_of h.1, symm_of hS, x1, ← Matrix.mul_assoc] at this
      let G := B * X' * Y * X' * Bᵀ
      have hG : G.PosSemidef := by
        have := conj h.1 (B * X'); rw [transpose_mul, x1] at this
        simpa only [G, Matrix.mul_assoc] using this
      have YG : Y = Bᵀ * G * B := by
        calc Y = S * X' * (Y * X' * S) := by rw [← Y1]; exact Y2
          _ = _ := by simp only [G, hB, Matrix.mul_assoc]
      have a : (C * Y).trace = (G * (B * C * Bᵀ)).trace := by
        rw [YG, trace_mul_comm C, show Bᵀ * G * B * C = Bᵀ * (G * B * C) by simp only [Matrix.mul_assoc], trace_mul_comm]; simp only [Matrix.mul_assoc]
      have b : ∑ i, (F * Y * Fᵀ) i i * max (d i) 0 = (G * (U * diagonal (fun i => max (d i) 0) * Uᵀ)).trace := by
        rw [← trace_diagonal_mul, FF, YG]
        rw [show B * C * (Bᵀ * G * B) * C * Bᵀ = (B * C * Bᵀ) * G * (B * C * Bᵀ) by simp only [Matrix.mul_assoc], e]
        rw [show Uᵀ * (U * diagonal d * Uᵀ * G * (U * diagonal d * Uᵀ)) * U = (Uᵀ * U) * diagonal d * (Uᵀ * G * U) * diagonal d * (Uᵀ * U) by
          simp only [Matrix.mul_assoc], u1, Matrix.one_mul, Matrix.mul_one]
        rw [show diagonal (fun i => max (d i) 0) * (diagonal f * (diagonal d * (Uᵀ * G * U) * diagonal d) * diagonal f) =
          (diagonal (fun i => max (d i) 0) * diagonal f * diagonal d) * ((Uᵀ * G * U) * (diagonal d * diagonal f)) by simp only [Matrix.mul_assoc],
          trace_mul_comm, Matrix.mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
        rw [show G * (U * diagonal (fun i => max (d i) 0) * Uᵀ) = (G * U * diagonal (fun i => max (d i) 0)) * Uᵀ by simp only [Matrix.mul_assoc], trace_mul_comm _ Uᵀ]
        simp only [← Matrix.mul_assoc]
        congr 3; funext i; simp only [f]; split_ifs with hd
        · rw [max_eq_left hd.le]; field_simp
        · rw [max_eq_right (not_lt.1 hd)]; ring
      rw [a, b, e]
      have p : (U * diagonal (fun i => max (d i) 0 - d i) * Uᵀ).PosSemidef := conj (PosSemidef.diagonal fun i => by simp) U
      have := trace_mul_nonneg hG p
      rw [← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub] at this
      linarith
    rw [rhs]
    refine low.trans ?_
    have := sum_mul_le_top (t := 1) (l := r) (fun i => le_max_right (d i) 0) (Tt r) (q := fun i => (F * Y * Fᵀ) i i) (fun i => q0.diag_nonneg)
      (fun i => by have := q1.diag_nonneg (i := i); simpa using this) (by rw [one_mul]; exact q)
    simpa using this

/-! ### One step, for all levels at once -/

/-- Level `j` keeps `2 ^ j` more directions than level `j - 1`, those that matter most in what is left, and all that level `j - 1` keeps. -/
private theorem exists_levels {W : Matrix ι ι ℝ} {E : ℕ → Matrix ι ι ℝ} {κ : ℕ → ℝ} (hE : ∀ l, (E l)ᵀ = E l ∧ (E l).rank ≤ l)
    (hκ : ∀ (p q : ℕ) (R : Matrix ι ι ℝ), q ≤ p → R.PosSemidef → R * E p = 0 → ((p : ℝ) - q) * (W * R).trace ≤ (κ p - κ q) * R.trace)
    {S : ℕ → Matrix ι ι ℝ} (hS : ∀ j, (S j).PosSemidef) (mS : ∀ j, (S (j + 1) - S j).PosSemidef) :
    ∃ Y : ℕ → Matrix ι ι ℝ, (∀ j, Held (2 ^ (j + 1) - 1) (S j) (Y j)) ∧ (∀ j, (Y (j + 1) - Y j).PosSemidef) ∧
      ∀ j, ((2 ^ j : ℕ) - (2 ^ j / 2 : ℕ) : ℝ) * (W * (S j - Y j)).trace ≤ (κ (2 ^ j) - κ (2 ^ j / 2)) * (S j - Y j).trace := by
  have one (Δ : Matrix ι ι ℝ) (h : Δ.PosSemidef) (j : ℕ) : ∃ Z : Matrix ι ι ℝ, Held (2 ^ j) Δ Z ∧
      ((2 ^ j : ℕ) - (2 ^ j / 2 : ℕ) : ℝ) * (W * (Δ - Z)).trace ≤ (κ (2 ^ j) - κ (2 ^ j / 2)) * (Δ - Z).trace := by
    obtain ⟨P, h1, h2, h3, h4⟩ := exists_tell h (hE (2 ^ j)).1
    refine ⟨P * Δ, held_of_fit h h1 h3 (h2.trans (hE _).2), hκ _ _ _ (Nat.div_le_self _ _) (fit_posSemidef h h1 h3).2 ?_⟩
    rwa [Matrix.sub_mul 1 P Δ, Matrix.one_mul] at h4
  choose! Z z1 z2 using one
  let Y : ℕ → Matrix ι ι ℝ := fun j => Nat.rec (Z (S 0) 0) (fun j Y => Y + Z (S (j + 1) - Y) (j + 1)) j
  have Ys (j) : Y (j + 1) = Y j + Z (S (j + 1) - Y j) (j + 1) := rfl
  have held (j : ℕ) : Held (2 ^ (j + 1) - 1) (S j) (Y j) := by
    induction j with
    | zero => exact z1 _ (hS 0) 0
    | succ j ih =>
      have a := ih.mono (mS j)
      have b := a.add (z1 _ a.2.1 (j + 1))
      rw [show 2 ^ (j + 1) - 1 + 2 ^ (j + 1) = 2 ^ (j + 1 + 1) - 1 by have := Nat.one_le_two_pow (n := j + 1); rw [pow_succ 2 (j + 1)]; omega] at b
      exact b
  refine ⟨Y, held, fun j => ?_, fun j => ?_⟩
  · have := (z1 _ ((held j).mono (mS j)).2.1 (j + 1)).1
    rwa [Ys, add_sub_cancel_left]
  · cases j with
    | zero => exact z2 _ (hS 0) 0
    | succ j =>
      have := z2 _ ((held j).mono (mS j)).2.1 (j + 1)
      rwa [sub_sub] at this

/-! ### The random steps -/

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Ω → ι → ι → ℝ} {b : ℕ → ℝ}

/-- The second moments after a random step, if they are `Y` before it. -/
private noncomputable def push (μ : Measure Ω) (A : Ω → ι → ι → ℝ) (Y : Matrix ι ι ℝ) : Matrix ι ι ℝ := pull μ (fun ω s t => A ω t s) Y

private theorem transposed (h : RandomSteps μ A b) : RandomSteps μ (fun i ω s t => A i ω t s) b where
  measurable i := measurable_pi_lambda _ fun s => measurable_pi_lambda _ fun t => (measurable_pi_apply s).comp ((measurable_pi_apply t).comp (h.measurable i))
  memLp i s t := h.memLp i t s
  indep := h.indep.comp (fun _ a s t => a t s) fun _ => by fun_prop
  nonneg := h.nonneg
  col_le i x := by
    have := h.row_le i x
    have e (ω : Ω) : of (fun s t => A i ω t s) *ᵥ x = x ᵥ* of (A i ω) := by rw [← vecMul_transpose]; rfl
    simpa only [e] using this
  row_le i x := by
    have := h.col_le i x
    have e (ω : Ω) : x ᵥ* of (fun s t => A i ω t s) = of (A i ω) *ᵥ x := by rw [← mulVec_transpose]; rfl
    simpa only [e] using this

private theorem pull_sub {A : Ω → ι → ι → ℝ} (hA : ∀ s t, MemLp (fun ω => A ω s t) 2 μ) (M N : Matrix ι ι ℝ) : pull μ A (M - N) = pull μ A M - pull μ A N := by
  ext s t
  simp only [pull, of_apply, Matrix.sub_apply, Matrix.mul_sub, Matrix.sub_mul]
  exact integral_sub (integrable_pull hA M s t) (integrable_pull hA N s t)

private theorem pull_transpose (A : Ω → ι → ι → ℝ) (M : Matrix ι ι ℝ) : (pull μ A M)ᵀ = pull μ A Mᵀ := by
  ext s t
  simp only [pull, of_apply, transpose_apply]
  congr 1; funext ω
  rw [← transpose_apply ((of (A ω))ᵀ * M * of (A ω)), transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]

private theorem trace_integral (N : Matrix ι ι ℝ) {f : Ω → Matrix ι ι ℝ} (hf : ∀ s t, Integrable (fun ω => f ω s t) μ) :
    (N * of fun s t => ∫ ω, f ω s t ∂μ).trace = ∫ ω, (N * f ω).trace ∂μ := by
  simp only [trace, Matrix.diag, mul_apply, of_apply]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => (hf t s).const_mul (N s t)]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun t _ => (hf t s).const_mul (N s t)]
  exact sum_congr rfl fun t _ => (integral_const_mul _ _).symm

private theorem trace_pull_mul {A : Ω → ι → ι → ℝ} (hA : ∀ s t, MemLp (fun ω => A ω s t) 2 μ) (M Y : Matrix ι ι ℝ) :
    (pull μ A M * Y).trace = (M * push μ A Y).trace := by
  have l := trace_integral (μ := μ) Y (integrable_pull hA M)
  have r := trace_integral (μ := μ) M (integrable_pull (A := fun ω s t => A ω t s) (fun s t => hA t s) Y)
  rw [trace_mul_comm]
  refine l.trans (Eq.trans ?_ r.symm)
  congr 1; funext ω
  have e : (of fun s t => A ω t s) = (of (A ω))ᵀ := rfl
  rw [e, transpose_transpose, trace_mul_comm Y, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]

private theorem push_posSemidef (h : RandomSteps μ A b) (i : ℕ) {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) : (push μ (A i) Y).PosSemidef :=
  pull_posSemidef ((transposed h).memLp i) hY

private theorem push_sub (h : RandomSteps μ A b) (i : ℕ) (Y Z : Matrix ι ι ℝ) : push μ (A i) (Y - Z) = push μ (A i) Y - push μ (A i) Z :=
  pull_sub ((transposed h).memLp i) Y Z

private theorem trace_push_le (h : RandomSteps μ A b) (i : ℕ) {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) : (push μ (A i) Y).trace ≤ b i * Y.trace :=
  trace_pull_le (transposed h) i hY

/-- A step makes no part of the identity larger than `b`. -/
private theorem push_le (h : RandomSteps μ A b) (i : ℕ) {G : Matrix ι ι ℝ} (hG : (1 - G).PosSemidef) : (b i • 1 - push μ (A i) G).PosSemidef := by
  have o : (b i • 1 - push μ (A i) 1).PosSemidef := by
    have s := push_posSemidef h i (PosSemidef.one (n := ι) (R := ℝ))
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, symm_of s, transpose_smul, transpose_one]
    · have := (integral_form ((transposed h).memLp i) (x := fun _ => x) (y := fun _ => x) (fun s => memLp_const _) (fun s => memLp_const _)
        (indepFun_const_right _ _) 1).2
      simp only [one_mulVec] at this
      rw [integral_const, probReal_univ, one_smul] at this
      have c := (transposed h).col_le i x
      rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, push, ← this]
      linarith
  have := o.add (push_posSemidef h i hG)
  rwa [push_sub h, sub_add_sub_cancel] at this

/-- One step of the error, for any projection. -/
private theorem error_form_succ (h : RandomSteps μ A b) (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) (n : ℕ) {W : Matrix ι ι ℝ} (hW : Wᵀ = W) (N M : Matrix ι ι ℝ) :
    ∫ ω, ((run (fun i => A i ω) v (n + 1) - simplified (fun i => A i ω) P v (n + 1)) ⬝ᵥ (W *ᵥ (run (fun i => A i ω) v (n + 1) - simplified (fun i => A i ω) P v (n + 1))) +
      2 * ((run (fun i => A i ω) v (n + 1) - simplified (fun i => A i ω) P v (n + 1)) ⬝ᵥ (N *ᵥ simplified (fun i => A i ω) P v (n + 1))) +
      simplified (fun i => A i ω) P v (n + 1) ⬝ᵥ (M *ᵥ simplified (fun i => A i ω) P v (n + 1))) ∂μ =
    ∫ ω, ((run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n) ⬝ᵥ (pull μ (A n) W *ᵥ (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n)) +
      2 * ((run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n) ⬝ᵥ (pull μ (A n) (W * (1 - P n) + N * P n) *ᵥ simplified (fun i => A i ω) P v n)) +
      simplified (fun i => A i ω) P v n ⬝ᵥ (pull μ (A n) ((1 - P n)ᵀ * W * (1 - P n) + (1 - P n)ᵀ * N * P n + ((1 - P n)ᵀ * N * P n)ᵀ + (P n)ᵀ * M * P n) *ᵥ
        simplified (fun i => A i ω) P v n)) ∂μ := by
  have mG := (memLp_states h P v n).2
  have mD (s) : MemLp (fun ω => (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n) s) 2 μ := ((memLp_states h P v n).1 s).sub (mG s)
  have iP := indep_sub h P v n
  have iD := iP.comp measurable_id measurable_fst
  have iG := iP.comp measurable_id measurable_snd
  have a1 := integral_form (h.memLp n) mD mD (iD.comp measurable_id (measurable_id.prodMk measurable_id)) W
  have a2 := integral_form (h.memLp n) mD mG iP (W * (1 - P n) + N * P n)
  have a3 := integral_form (h.memLp n) mG mG (iG.comp measurable_id (measurable_id.prodMk measurable_id))
    ((1 - P n)ᵀ * W * (1 - P n) + (1 - P n)ᵀ * N * P n + ((1 - P n)ᵀ * N * P n)ᵀ + (P n)ᵀ * M * P n)
  have i1 := integrable_form mD mD (pull μ (A n) W)
  have i2 := integrable_form mD mG (pull μ (A n) (W * (1 - P n) + N * P n))
  have i3 := integrable_form mG mG (pull μ (A n) ((1 - P n)ᵀ * W * (1 - P n) + (1 - P n)ᵀ * N * P n + ((1 - P n)ᵀ * N * P n)ᵀ + (P n)ᵀ * M * P n))
  rw [integral_three i1 i2 i3, ← a1.2, ← a2.2, ← a3.2, ← integral_three a1.1 a2.1 a3.1]
  congr 1; funext ω
  rw [error_succ, simplified]
  generalize of (A n ω) *ᵥ (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n) = p
  generalize of (A n ω) *ᵥ simplified (fun i => A i ω) P v n = q
  have tr (L K : Matrix ι ι ℝ) (x y : ι → ℝ) : (L *ᵥ x) ⬝ᵥ (K *ᵥ y) = x ⬝ᵥ ((Lᵀ * K) *ᵥ y) := by rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have sy : q ⬝ᵥ (((1 - P n)ᵀ * N * P n)ᵀ *ᵥ q) = q ⬝ᵥ (((1 - P n)ᵀ * N * P n) *ᵥ q) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  have sw : ((1 - P n) *ᵥ q) ⬝ᵥ (W *ᵥ p) = p ⬝ᵥ (W *ᵥ ((1 - P n) *ᵥ q)) := symm_form hW _ _
  simp only [add_mulVec, mulVec_add, dotProduct_add, add_dotProduct, sy, sw]
  simp only [mulVec_mulVec, tr, ← Matrix.mul_assoc]
  ring

/-- **From mixtures to projections.** If mixtures of projections of rank at most `r` keep the second moments `V`, some projections of rank at most `r` do as well. -/
private theorem exists_real (h : RandomSteps μ A b) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (k r : ℕ) (v : ι → ℝ) {V : ℕ → Matrix ι ι ℝ} (hV : ∀ i, (V i).PosSemidef)
    (held : ∀ i, Held r (push μ (A i) (V i)) (V (i + 1))) (h0 : V 0 = vecMulVec v v) :
    ∃ P : ℕ → Matrix ι ι ℝ, (∀ i, P i * P i = P i ∧ (P i).rank ≤ r) ∧
      meanError μ A P v Q k ≤ ∑ i ∈ range k, (weight μ A Q k (i + 1) * (push μ (A i) (V i) - V (i + 1))).trace := by
  have main (d : ℕ) (hd : d ≤ k) : ∃ (P : ℕ → Matrix ι ι ℝ) (N M : Matrix ι ι ℝ), (∀ i, P i * P i = P i ∧ (P i).rank ≤ r) ∧ Mᵀ = M ∧
      (M * V (k - d)).trace ≤ ∑ i ∈ Ico (k - d) k, (weight μ A Q k (i + 1) * (push μ (A i) (V i) - V (i + 1))).trace ∧
      ∀ P' : ℕ → Matrix ι ι ℝ, (∀ i, k - d ≤ i → P' i = P i) → meanError μ A P' v Q k =
        ∫ ω, ((run (fun i => A i ω) v (k - d) - simplified (fun i => A i ω) P' v (k - d)) ⬝ᵥ
          (weight μ A Q k (k - d) *ᵥ (run (fun i => A i ω) v (k - d) - simplified (fun i => A i ω) P' v (k - d))) +
          2 * ((run (fun i => A i ω) v (k - d) - simplified (fun i => A i ω) P' v (k - d)) ⬝ᵥ (N *ᵥ simplified (fun i => A i ω) P' v (k - d))) +
          simplified (fun i => A i ω) P' v (k - d) ⬝ᵥ (M *ᵥ simplified (fun i => A i ω) P' v (k - d))) ∂μ := by
    induction d with
    | zero => exact ⟨fun _ => 0, 0, 0, fun i => by simp, by simp, by simp, fun P' _ => by simp [meanError, weight_self]⟩
    | succ d ih =>
      obtain ⟨P, N, M, h1, h2, h3, h4⟩ := ih (by omega)
      set n := k - (d + 1) with hn
      have e : k - d = n + 1 := by omega
      rw [e] at h3 h4
      have wS := weight_posSemidef h hQ k (n + 1)
      set W := weight μ A Q k (n + 1) with hW
      have sS := push_posSemidef h n (hV n)
      obtain ⟨p, p1, p2, p3, p4⟩ := (held n).exists_fit sS (C := W - M) (by rw [transpose_sub, symm_of wS, h2])
      set S := push μ (A n) (V n) with hS
      let G := (1 - p)ᵀ * W * (1 - p) + (1 - p)ᵀ * N * p + ((1 - p)ᵀ * N * p)ᵀ + pᵀ * M * p
      refine ⟨Function.update P n p, pull μ (A n) (W * (1 - p) + N * p), pull μ (A n) G, fun i => ?_, ?_, ?_, fun P' hP' => ?_⟩
      · by_cases hi : i = n
        · subst hi; simpa using ⟨p1, p2⟩
        · simpa [hi] using h1 i
      · rw [pull_transpose]; congr 1
        simp only [G, transpose_add, transpose_mul, transpose_transpose, symm_of wS, h2, Matrix.mul_assoc]; abel
      · have a : p * S * pᵀ = p * S := by rw [Matrix.mul_assoc, ← p3, ← Matrix.mul_assoc, p1]
        have z : p * S * (1 - p)ᵀ = 0 := by rw [transpose_sub, transpose_one, Matrix.mul_sub, Matrix.mul_one, a, sub_self]
        have g1 : ((1 - p)ᵀ * W * (1 - p) * S).trace = (W * (S - p * S)).trace := by
          have : (1 - p) * S * (1 - p)ᵀ = S - p * S := by rw [Matrix.sub_mul 1 p S, Matrix.one_mul, Matrix.sub_mul, z, sub_zero, transpose_sub, transpose_one, Matrix.mul_sub, Matrix.mul_one, ← p3]
          rw [← this, show (1 - p)ᵀ * W * (1 - p) * S = (1 - p)ᵀ * (W * (1 - p) * S) by simp only [Matrix.mul_assoc], trace_mul_comm]; simp only [Matrix.mul_assoc]
        have g2 : ((1 - p)ᵀ * N * p * S).trace = 0 := by
          rw [show (1 - p)ᵀ * N * p * S = (1 - p)ᵀ * (N * (p * S)) by simp only [Matrix.mul_assoc], trace_mul_comm, Matrix.mul_assoc, z, Matrix.mul_zero, trace_zero]
        have g3 : (((1 - p)ᵀ * N * p)ᵀ * S).trace = 0 := by
          rw [← trace_transpose, transpose_mul, transpose_transpose, symm_of sS, trace_mul_comm, g2]
        have g4 : (pᵀ * M * p * S).trace = (M * (p * S)).trace := by
          rw [show pᵀ * M * p * S = pᵀ * (M * (p * S)) by simp only [Matrix.mul_assoc], trace_mul_comm, Matrix.mul_assoc, a]
        have gG : (G * S).trace = (W * (S - p * S)).trace + (M * (p * S)).trace := by simp only [G, Matrix.add_mul, trace_add, g1, g2, g3, g4]; ring
        rw [trace_pull_mul (h.memLp n), ← hS, gG, sum_eq_sum_Ico_succ_bot (by omega)]
        simp only [Matrix.mul_sub, trace_sub, Matrix.sub_mul] at p4 h3 ⊢
        linarith
      · have q : P' n = p := by rw [hP' n le_rfl]; simp
        rw [h4 P' fun i hi => by rw [hP' i (by omega), Function.update_of_ne (by omega)], error_form_succ h P' v n (symm_of wS), q, ← weight_of_lt (by omega)]
  obtain ⟨P, N, M, h1, -, h3, h4⟩ := main k le_rfl
  refine ⟨P, h1, ?_⟩
  rw [h4 P fun _ _ => rfl]
  simp only [Nat.sub_self] at h3 ⊢
  refine le_trans (le_of_eq ?_) (h3.trans (by rw [range_eq_Ico]))
  simp only [run, simplified, sub_self, zero_dotProduct, mul_zero, zero_add, integral_const, probReal_univ, one_smul]
  rw [h0, trace_mul_comm, vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec]; exact dotProduct_comm _ _

/-! ### All steps -/

/-- What the levels `0, …, n` can still lose, if level `j` holds a mean squared length of `a j`, the sums of the largest weights are `κ`, and all weights add up to at most `B`. -/
private def account (n : ℕ) (B : ℝ) (κ a : ℕ → ℝ) : ℝ := B * a n - ∑ l ∈ range n, (a (l + 1) - a l) * κ (2 ^ l)

private theorem account_ge {n : ℕ} {B : ℝ} {κ a : ℕ → ℝ} (h0 : κ 0 = 0) (hB : κ (2 ^ n) ≤ B) (ha : 0 ≤ a n) :
    ∑ j ∈ range (n + 1), (κ (2 ^ j) - κ (2 ^ j / 2)) * a j ≤ account n B κ a := by
  have e : ∑ j ∈ range (n + 1), (κ (2 ^ j) - κ (2 ^ j / 2)) * a j = κ (2 ^ n) * a n - ∑ l ∈ range n, (a (l + 1) - a l) * κ (2 ^ l) := by
    clear ha hB
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [sum_range_succ, ih, sum_range_succ _ n, show 2 ^ (n + 1) / 2 = 2 ^ n by rw [pow_succ]; omega]; ring
  rw [e, account]
  have := mul_le_mul_of_nonneg_right hB ha
  linarith

private theorem account_sub (n : ℕ) (B : ℝ) (κ a a' : ℕ → ℝ) : account n B κ (fun j => a j - a' j) = account n B κ a - account n B κ a' := by
  have : ∑ l ∈ range n, (a (l + 1) - a' (l + 1) - (a l - a' l)) * κ (2 ^ l) =
      ∑ l ∈ range n, (a (l + 1) - a l) * κ (2 ^ l) - ∑ l ∈ range n, (a' (l + 1) - a' l) * κ (2 ^ l) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun l _ => by ring
  simp only [account, this]; ring

private theorem meanError_nonneg {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) (k : ℕ) : 0 ≤ meanError μ A P v Q k :=
  integral_nonneg fun ω => by
    have := hQ.dotProduct_mulVec_nonneg (run (fun i => A i ω) v k - simplified (fun i => A i ω) P v k)
    rwa [star_trivial] at this

/-- The levels `0, …, n` with `1, 3, 7, …` directions: their errors, weighted by the number of budgets that use them, add up to at most `4` times the scale. -/
private theorem exists_level_projections (h : RandomSteps μ A b) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (k n : ℕ) (v : ι → ℝ) :
    ∃ P : ℕ → ℕ → Matrix ι ι ℝ, (∀ j i, P j i * P j i = P j i ∧ (P j i).rank ≤ 2 ^ (j + 1) - 1) ∧
      ∑ j ∈ range (n + 1), (2 : ℝ) ^ (j + 1) * meanError μ A (P j) v Q k ≤ 4 * ((∏ i ∈ range k, b i) * Q.trace * (v ⬝ᵥ v)) := by
  have wS (i) := weight_posSemidef h hQ k i
  choose E κ κ0 κm κt hE hG hR using fun i => exists_main (wS i)
  -- the plan: mixtures of projections, for all levels at once
  let State := {V : ℕ → Matrix ι ι ℝ // (∀ j, (V j).PosSemidef) ∧ ∀ j, (V (j + 1) - V j).PosSemidef}
  have next (i : ℕ) (V : State) := exists_levels (W := weight μ A Q k (i + 1)) (E := E (i + 1)) (κ := κ (i + 1)) (fun l => ⟨(hE (i + 1) l).1, (hE (i + 1) l).2.2.1⟩)
    (hR (i + 1)) (S := fun j => push μ (A i) (V.1 j)) (fun j => push_posSemidef h i (V.2.1 j)) (fun j => by rw [← push_sub h]; exact push_posSemidef h i (V.2.2 j))
  choose Y Y1 Y2 Y3 using next
  let V : ℕ → State := fun i => Nat.rec ⟨fun _ => vecMulVec v v, fun _ => by simpa using posSemidef_vecMulVec_self_star v, fun _ => by simpa using PosSemidef.zero⟩
    (fun i V => ⟨Y i V, fun j => (Y1 i V j).1, Y2 i V⟩) i
  have Vs (i j) : (V (i + 1)).1 j = Y i (V i) j := rfl
  let l (i j : ℕ) : ℝ := (weight μ A Q k (i + 1) * (push μ (A i) ((V i).1 j) - (V (i + 1)).1 j)).trace
  have real (j : ℕ) := exists_real h hQ k (2 ^ (j + 1) - 1) v (V := fun i => (V i).1 j) (fun i => (V i).2.1 j) (fun i => Y1 i (V i) j) rfl
  choose P P1 P2 using real
  refine ⟨P, P1, ?_⟩
  let B (i : ℕ) : ℝ := (∏ m ∈ Ico i k, b m) * Q.trace
  have κB (i m) : κ i m ≤ B i := (κt i m).trans (trace_weight_le h hQ k i)
  let a (i j : ℕ) : ℝ := ((V i).1 j).trace
  have a0 (i j) : 0 ≤ a i j := ((V i).2.1 j).trace_nonneg
  have am (i j) : 0 ≤ a i (j + 1) - a i j := by have := ((V i).2.2 j).trace_nonneg; rwa [trace_sub] at this
  have κs (i) (hi : i < k) (m) : κ i m ≤ b i * κ (i + 1) m := by
    obtain ⟨-, -, -, e4, e5, e6, e7⟩ := hE i m
    rw [← e7, trace_mul_comm, weight_of_lt hi, trace_pull_mul (h.memLp i), trace_mul_comm]
    exact hG (i + 1) m (b i) _ (push_posSemidef h i e5) (push_le h i e6) ((trace_push_le h i e5).trans (mul_le_mul_of_nonneg_left e4 (h.nonneg i)))
  have step (i : ℕ) (hi : i < k) : ∑ j ∈ range (n + 1), (((2 ^ j : ℕ) : ℝ) - (2 ^ j / 2 : ℕ)) * l i j + account n (B (i + 1)) (κ (i + 1)) (a (i + 1)) ≤ account n (B i) (κ i) (a i) := by
    let s : ℕ → ℝ := fun j => (push μ (A i) ((V i).1 j)).trace
    have x1 : ∑ j ∈ range (n + 1), (((2 ^ j : ℕ) : ℝ) - (2 ^ j / 2 : ℕ)) * l i j ≤ account n (B (i + 1)) (κ (i + 1)) (fun j => s j - a (i + 1) j) := by
      refine le_trans (sum_le_sum fun j _ => ?_) (account_ge (κ0 _) (κB _ _) ?_)
      · have := Y3 i (V i) j
        rw [trace_sub] at this; exact this
      · have := (Y1 i (V i) n).2.1.trace_nonneg
        rw [trace_sub] at this; exact this
    rw [account_sub] at x1
    have x2 : 0 ≤ account n (B (i + 1)) (κ (i + 1)) (fun j => b i * a i j - s j) := by
      have nn (j) : 0 ≤ b i * a i j - s j := sub_nonneg.2 (trace_push_le h i ((V i).2.1 j))
      exact (sum_nonneg fun j _ => mul_nonneg (sub_nonneg.2 (κm _ (Nat.div_le_self _ _))) (nn j)).trans (account_ge (κ0 _) (κB _ _) (nn n))
    rw [account_sub] at x2
    have x3 : account n (B (i + 1)) (κ (i + 1)) (fun j => b i * a i j) ≤ account n (B i) (κ i) (a i) := by
      have e : B i = b i * B (i + 1) := by simp only [B]; rw [prod_eq_prod_Ico_succ_bot hi]; ring
      have : ∑ l ∈ range n, (a i (l + 1) - a i l) * κ i (2 ^ l) ≤ ∑ l ∈ range n, (b i * a i (l + 1) - b i * a i l) * κ (i + 1) (2 ^ l) := by
        refine sum_le_sum fun m _ => ?_
        have := mul_le_mul_of_nonneg_left (κs i hi (2 ^ m)) (am i m)
        linarith
      simp only [account, e]; linarith
    linarith
  have total (m : ℕ) (hm : m ≤ k) : ∑ i ∈ range m, ∑ j ∈ range (n + 1), (((2 ^ j : ℕ) : ℝ) - (2 ^ j / 2 : ℕ)) * l i j + account n (B m) (κ m) (a m) ≤ account n (B 0) (κ 0) (a 0) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ]; linarith [step m (by omega), ih (by omega)]
  have start : account n (B 0) (κ 0) (a 0) = (∏ i ∈ range k, b i) * Q.trace * (v ⬝ᵥ v) := by
    have c (j) : a 0 j = v ⬝ᵥ v := trace_vecMulVec v v
    simp only [account, c, sub_self, zero_mul, sum_const_zero, sub_zero, B, range_eq_Ico]
  have rest : 0 ≤ account n (B k) (κ k) (a k) :=
    (sum_nonneg fun j _ => mul_nonneg (sub_nonneg.2 (κm _ (Nat.div_le_self _ _))) (a0 k j)).trans (account_ge (κ0 _) (κB _ _) (a0 k n))
  have fin := total k le_rfl
  rw [start, sum_comm] at fin
  have eP (j) : 0 ≤ meanError μ A (P j) v Q k := meanError_nonneg hQ _ v k
  have per (j : ℕ) : (2 : ℝ) ^ (j + 1) * meanError μ A (P j) v Q k ≤ 4 * ∑ i ∈ range k, (((2 ^ j : ℕ) : ℝ) - (2 ^ j / 2 : ℕ)) * l i j := by
    have c : (2 : ℝ) ^ (j + 1) ≤ 4 * (((2 ^ j : ℕ) : ℝ) - (2 ^ j / 2 : ℕ)) := by
      cases j with
      | zero => norm_num
      | succ j => rw [show 2 ^ (j + 1) / 2 = 2 ^ j by rw [pow_succ]; omega]; push_cast; rw [pow_succ, pow_succ]; linarith
    have c0 : 0 ≤ ((2 ^ j : ℕ) : ℝ) - (2 ^ j / 2 : ℕ) := sub_nonneg.2 (by exact_mod_cast Nat.div_le_self _ _)
    rw [← mul_sum]
    calc _ ≤ 4 * (((2 ^ j : ℕ) : ℝ) - (2 ^ j / 2 : ℕ)) * meanError μ A (P j) v Q k := mul_le_mul_of_nonneg_right c (eP j)
      _ ≤ 4 * (((2 ^ j : ℕ) : ℝ) - (2 ^ j / 2 : ℕ)) * ∑ i ∈ range k, l i j := mul_le_mul_of_nonneg_left (P2 j) (by positivity)
      _ = _ := by ring
  refine (sum_le_sum fun j _ => per j).trans ?_
  rw [← mul_sum]; linarith

private theorem meanError_one (P : ℕ → Matrix ι ι ℝ) (hP : ∀ i, P i = 1) (v : ι → ℝ) (Q : Matrix ι ι ℝ) (k : ℕ) : meanError μ A P v Q k = 0 := by
  have e (ω : Ω) (n : ℕ) : simplified (fun i => A i ω) P v n = run (fun i => A i ω) v n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [simplified, run, ih, hP, one_mulVec]
  simp [meanError, e]

/-- Budgets from `2 ^ (j + 1) - 1` on use level `j`. -/
private theorem sum_log (g : ℕ → ℝ) (n : ℕ) : ∑ x ∈ Ico 2 (2 ^ (n + 2)), g (Nat.log 2 x - 1) = ∑ j ∈ range (n + 1), 2 ^ (j + 1) * g j := by
  have block (j : ℕ) : ∑ x ∈ Ico (2 ^ (j + 1)) (2 ^ (j + 2)), g (Nat.log 2 x - 1) = 2 ^ (j + 1) * g j := by
    rw [sum_congr rfl (g := fun _ => g j) fun x hx => by
      rw [mem_Ico] at hx; rw [Nat.log_eq_of_pow_le_of_lt_pow hx.1 hx.2, Nat.add_sub_cancel]]
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 ^ (j + 2) - 2 ^ (j + 1) = 2 ^ (j + 1) by rw [pow_succ 2 (j + 1)]; omega]; push_cast; ring
  induction n with
  | zero => simpa using block 0
  | succ n ih =>
    rw [sum_range_succ, ← ih, ← block (n + 1)]
    refine (sum_Ico_consecutive _ ?_ (Nat.pow_le_pow_right two_pos (by omega))).symm
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)

/-- If budget `m` does at least as well as its level, the errors over all budgets add up to at most the weighted sum over the levels. -/
private theorem sum_budgets {f g : ℕ → ℝ} (g0 : ∀ j, 0 ≤ g j) {N : ℕ} (f0 : ∀ m, N ≤ m → f m = 0) (fg : ∀ m, 0 < m → f m ≤ g (Nat.log 2 (m + 1) - 1)) (M : ℕ) :
    ∑ m ∈ range M, f (m + 1) ≤ ∑ j ∈ range (N + 1), 2 ^ (j + 1) * g j := by
  rw [← sum_log]
  calc ∑ m ∈ range M, f (m + 1) = ∑ m ∈ (range M).filter (· + 1 < N), f (m + 1) := by
        rw [sum_filter]; refine sum_congr rfl fun m _ => ?_
        split_ifs with q
        · rfl
        · exact f0 _ (not_lt.1 q)
    _ ≤ ∑ m ∈ (range M).filter (· + 1 < N), g (Nat.log 2 (m + 2) - 1) := sum_le_sum fun m _ => by
        have := fg (m + 1) (Nat.succ_pos m)
        rwa [show m + 1 + 1 = m + 2 from rfl] at this
    _ = ∑ x ∈ ((range M).filter (· + 1 < N)).image (· + 2), g (Nat.log 2 x - 1) := by
        rw [sum_image]; intro x _ y _ e; exact Nat.add_right_cancel e
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => g0 _
        obtain ⟨m, hm, rfl⟩ := mem_image.1 hx
        have q := (mem_filter.1 hm).2
        have : N + 2 < 2 ^ (N + 2) := Nat.lt_two_pow_self
        rw [mem_Ico]; omega

private theorem rank_level {m : ℕ} (h : 0 < m) : 2 ^ (Nat.log 2 (m + 1) - 1 + 1) - 1 ≤ m := by
  have a : 1 ≤ Nat.log 2 (m + 1) := Nat.log_pos one_lt_two (by omega)
  have := Nat.pow_log_le_self 2 (x := m + 1) (by omega)
  rw [Nat.sub_add_cancel a]; omega

/-- For one budget: the better one of a given level and of `exists_simplification_of_moment`. -/
private theorem exists_budget (h : RandomSteps μ A b) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (k : ℕ) (v : ι → ℝ) (m : ℕ) {L : ℕ → Matrix ι ι ℝ}
    (hL : 0 < m → ∀ i, L i * L i = L i ∧ (L i).rank ≤ m) : ∃ P : ℕ → Matrix ι ι ℝ, (∀ i, P i * P i = P i ∧ (P i).rank ≤ m) ∧
      meanError μ A P v Q k ≤ (∏ i ∈ range k, b i) * Q.trace * (v ⬝ᵥ v) / (m + 1) ∧ (Fintype.card ι ≤ m → meanError μ A P v Q k = 0) ∧
      (0 < m → meanError μ A P v Q k ≤ meanError μ A L v Q k) := by
  by_cases hm : Fintype.card ι ≤ m
  · have z := meanError_one (μ := μ) (A := A) (fun _ => 1) (fun _ => rfl) v Q k
    have sc : 0 ≤ (∏ i ∈ range k, b i) * Q.trace * (v ⬝ᵥ v) :=
      mul_nonneg (mul_nonneg (prod_nonneg fun i _ => h.nonneg i) hQ.trace_nonneg) (sum_nonneg fun i _ => mul_self_nonneg _)
    refine ⟨fun _ => 1, fun _ => ⟨one_mul 1, by rwa [rank_one]⟩, ?_, fun _ => z, fun _ => ?_⟩
    · rw [z]; exact div_nonneg sc (by positivity)
    · rw [z]; exact meanError_nonneg hQ _ v k
  · obtain ⟨P, P1, P2⟩ := exists_simplification_of_moment h hQ k m v
    by_cases hc : 0 < m ∧ meanError μ A L v Q k ≤ meanError μ A P v Q k
    · exact ⟨L, hL hc.1, hc.2.trans P2, fun h => absurd h hm, fun _ => le_rfl⟩
    · exact ⟨P, P1, P2, fun h => absurd h hm, fun h0 => (not_le.1 fun q => hc ⟨h0, q⟩).le⟩

/-- **The errors over all budgets add up to at most `4` times the scale, without any symmetry.** For independent random linear steps with known laws, some projections of rank at most `m`, one after
each step, have mean squared errors that add up over all budgets `m = 1, 2, …` to at most `4` times the scale, for any number of steps. Each error is also at most `1 / (m + 1)` of
the scale, and it is `0` once `m` is the length of the state. -/
public theorem exists_simplifications (h : RandomSteps μ A b) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (k : ℕ) (v : ι → ℝ) :
    ∃ P : ℕ → ℕ → Matrix ι ι ℝ, (∀ m i, P m i * P m i = P m i ∧ (P m i).rank ≤ m) ∧
      (∀ m, meanError μ A (P m) v Q k ≤ (∏ i ∈ range k, b i) * Q.trace * (v ⬝ᵥ v) / (m + 1)) ∧ (∀ m, Fintype.card ι ≤ m → meanError μ A (P m) v Q k = 0) ∧
      ∀ M, ∑ m ∈ range M, meanError μ A (P (m + 1)) v Q k ≤ 4 * ((∏ i ∈ range k, b i) * Q.trace * (v ⬝ᵥ v)) := by
  obtain ⟨L, L1, L2⟩ := exists_level_projections h hQ k (Fintype.card ι) v
  choose P P1 P2 P3 P4 using fun m => exists_budget h hQ k v m (L := L (Nat.log 2 (m + 1) - 1)) fun h0 i => ⟨(L1 _ i).1, (L1 _ i).2.trans (rank_level h0)⟩
  exact ⟨P, P1, P2, P3, fun M => (sum_budgets (f := fun m => meanError μ A (P m) v Q k) (g := fun j => meanError μ A (L j) v Q k)
    (fun j => meanError_nonneg hQ _ v k) P3 P4 M).trans L2⟩

/-- **The same for products.** For the mean over a finite set of a product of independent random functions with mean squares of at most `b i`, the mean squared errors over all budgets add up to at
most `4 ∏ b`, for any number of factors and any laws. -/
public theorem exists_product_estimates_of_bound {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {F : ℕ → Ω → X → ℝ} (h : RandomFactors μ F b) (k : ℕ) :
    ∃ P : ℕ → ℕ → Matrix X X ℝ, (∀ m i, P m i * P m i = P m i ∧ (P m i).rank ≤ m) ∧
      (∀ m, ∫ ω, (mean (∏ i ∈ range k, F i ω) - mean (productEstimate (fun i => F i ω) (P m) k)) ^ 2 ∂μ ≤ (∏ i ∈ range k, b i) / (m + 1)) ∧
      (∀ m, Fintype.card X ≤ m → ∫ ω, (mean (∏ i ∈ range k, F i ω) - mean (productEstimate (fun i => F i ω) (P m) k)) ^ 2 ∂μ = 0) ∧
      ∀ M, ∑ m ∈ range M, ∫ ω, (mean (∏ i ∈ range k, F i ω) - mean (productEstimate (fun i => F i ω) (P (m + 1)) k)) ^ 2 ∂μ ≤ 4 * ∏ i ∈ range k, b i := by
  obtain ⟨P, h1, h2, h3, h4⟩ := exists_simplifications h.steps meanForm_posSemidef k 1
  simp only [meanError_diagonal, mul_assoc (∏ i ∈ range k, b i), trace_meanForm, mul_one] at h2 h3 h4
  exact ⟨P, h1, h2, h3, h4⟩

/-- **The same for products, compared with sampling.** For the mean over a finite set of a product of independent random functions, the mean squared errors over all budgets add up to at most `4` times the mean of
the squared product, for any number of factors and any laws. For `m` random inputs the mean squared error is a constant divided by `m`, and the sum is infinite. -/
public theorem exists_product_estimates {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {F : ℕ → Ω → X → ℝ} (hm : ∀ i, Measurable (F i)) (hF : ∀ i x, MemLp (fun ω => F i ω x) 2 μ)
    (hi : iIndepFun F μ) (pos : ∀ i x, 0 < ∫ ω, F i ω x ^ 2 ∂μ) (k : ℕ) :
    ∃ P : ℕ → ℕ → Matrix X X ℝ, (∀ m i, P m i * P m i = P m i ∧ (P m i).rank ≤ m) ∧
      (∀ m, ∫ ω, (mean (∏ i ∈ range k, F i ω) - mean (productEstimate (fun i => F i ω) (P m) k)) ^ 2 ∂μ ≤ (∫ ω, mean (fun x => (∏ i ∈ range k, F i ω x) ^ 2) ∂μ) / (m + 1)) ∧
      (∀ m, Fintype.card X ≤ m → ∫ ω, (mean (∏ i ∈ range k, F i ω) - mean (productEstimate (fun i => F i ω) (P m) k)) ^ 2 ∂μ = 0) ∧
      ∀ M, ∑ m ∈ range M, ∫ ω, (mean (∏ i ∈ range k, F i ω) - mean (productEstimate (fun i => F i ω) (P (m + 1)) k)) ^ 2 ∂μ ≤
        4 * ∫ ω, mean (fun x => (∏ i ∈ range k, F i ω x) ^ 2) ∂μ := by
  obtain ⟨A, Q, u, h, hQ, sc, tr⟩ := exists_rescaled hm hF hi pos (fun _ _ => le_rfl) k
  obtain ⟨P, h1, h2, h3, h4⟩ := exists_simplifications h hQ k u
  have := fun m => tr (P m) fun i => (h1 m i).1
  choose P' p1 p2 using this
  have le := sq_mean_root_le hm hF hi pos k
  simp only [prod_const_one, one_mul, sc] at h2 h4
  refine ⟨P', fun m i => ⟨(p1 m i).1, (p1 m i).2.trans (h1 m i).2⟩, fun m => ?_, fun m hm => ?_, fun M => ?_⟩
  · rw [p2]; exact (h2 m).trans (div_le_div_of_nonneg_right le (by positivity))
  · rw [p2]; exact h3 m hm
  · simp only [p2]; exact (h4 M).trans (by linarith)

end AISafetyAtlas.Learning.BudgetLevels

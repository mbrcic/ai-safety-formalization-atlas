module

public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# A short message for all covariances

`C` is the covariance matrix of `N` outputs, or any other positive semidefinite matrix. A message is made before it is known which entry of `C` will be asked for: two vectors of length `m` for each output. The
answer for the outputs `i` and `j` is the inner product of the first vector of `i` and the second vector of `j`.

* `sum_tails_le` -- for `σ 0 ≥ σ 1 ≥ … ≥ 0`, the sums of the squares after the first `m`, added up over `m = 1, 2, …`, are at most `((∑ σ)² - ∑ σ²) / 2`.
* `exists_messages` -- **for each `C` there are messages whose mean squared errors over all pairs add up, over all lengths `m = 1, 2, …`, to at most `((tr C)² - ∑ C i j²) / (2 N²)`.** The messages need no knowledge of the pair.

`m` random inputs give a message of the same form. Its mean squared error is a constant divided by `m`, so the sum over all `m` is infinite.

## Scope

* The bound holds for each matrix and not only on average, so also for a trained network. It is a statement about the length of the message. The time to find it is not treated: the proof takes the main directions of `C`.
* Covariances are of the outputs of a linear map, or of outputs whose covariance matrix is known. Nothing is said about networks that are not linear.

## Provenance

Lemma 5.19 and Theorem 5.18 of A. Basu and others, "Outperforming Monte Carlo in the average case using mechanistic estimators" (Alignment Research Center, 2026). The bounds here are at most half of those in print, as `σ i * σ j` is counted for
one order of `i` and `j` only. Print has in addition a random method with a bound on its time, which is not formalized. See `docs/provenance/covariance-sketch.md`.
-/

namespace AISafetyAtlas.Learning.CovarianceSketch

open Finset Matrix

/-- **The tails of a falling sequence.** The bound is reached if all `σ i` are the same. -/
public theorem sum_tails_le {N : ℕ} {σ : Fin N → ℝ} (h0 : ∀ i, 0 ≤ σ i) (anti : Antitone σ) (M : ℕ) : ∑ m ∈ range M, ∑ i : Fin N with m + 1 ≤ i.val, σ i ^ 2 ≤ ((∑ i, σ i) ^ 2 - ∑ i, σ i ^ 2) / 2 := by
  have a : ∑ m ∈ range M, ∑ i : Fin N with m + 1 ≤ i.val, σ i ^ 2 ≤ ∑ i, ∑ j with j < i, σ i * σ j := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul]
    have c : #{m ∈ range M | m + 1 ≤ (i : ℕ)} ≤ #{j | j < i} := by
      rw [show ({j | j < i} : Finset (Fin N)) = Iio i by ext; simp, Fin.card_Iio]
      exact (card_le_card fun m hm => mem_range.2 (mem_filter.1 hm).2).trans (card_range _).le
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (sq_nonneg _)).trans ?_
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun j hj => by rw [sq]; exact mul_le_mul_of_nonneg_left (anti (mem_filter.1 hj).2.le) (h0 i)
  have b : (∑ i, σ i) ^ 2 = ∑ i, σ i ^ 2 + 2 * ∑ i, ∑ j with j < i, σ i * σ j := by
    have e : ∑ i, ∑ j with i < j, σ i * σ j = ∑ i, ∑ j with j < i, σ i * σ j := by
      simp only [sum_filter]; rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]
    rw [sq, sum_mul_sum, two_mul]
    nth_rw 1 [← e]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [sum_filter]
    rw [show σ i ^ 2 = ∑ j, if j = i then σ i * σ j else 0 by simp [sq], ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with c | c | c
    · simp [c, c.ne', c.not_gt]
    · simp [c]
    · simp [c, c.ne, c.not_gt]
  linarith

variable {ι : Type*} [Fintype ι]

/-- The mean squared error over all pairs, if the message has the vectors `X i` and `Y j`. -/
@[expose] public noncomputable def pairError {m : ℕ} (C : Matrix ι ι ℝ) (X Y : Matrix ι (Fin m) ℝ) : ℝ := (∑ i, ∑ j, (C i j - X i ⬝ᵥ Y j) ^ 2) / Fintype.card ι ^ 2

/-- **A short message for all covariances.** -/
public theorem exists_messages {C : Matrix ι ι ℝ} (hC : C.PosSemidef) : ∃ X Y : ∀ m, Matrix ι (Fin m) ℝ, ∀ M, ∑ m ∈ range M, pairError C (X (m + 1)) (Y (m + 1)) ≤ (C.trace ^ 2 - ∑ i, ∑ j, C i j ^ 2) / (2 * Fintype.card ι ^ 2) := by
  classical
  set N := Fintype.card ι
  let e : Fin N ≃ ι := (Fintype.equivOfCardEq (Fintype.card_fin _))
  let σ : Fin N → ℝ := fun i => hC.isHermitian.eigenvalues (e i)
  let u : Fin N → ι → ℝ := fun i j => hC.isHermitian.eigenvectorBasis (e i) j
  have anti : Antitone σ := fun i j h => by
    have := hC.isHermitian.eigenvalues₀_antitone h
    simpa [σ, e, Matrix.IsHermitian.eigenvalues] using this
  have h0 (i) : 0 ≤ σ i := hC.eigenvalues_nonneg _
  have orth (i j) : ∑ a, u i a * u j a = if i = j then 1 else 0 := by
    have := orthonormal_iff_ite.1 hC.isHermitian.eigenvectorBasis.orthonormal (e j) (e i)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, e.injective.eq_iff] at this
    simpa [u, eq_comm] using this
  have spec (a b) : C a b = ∑ i, σ i * (u i a * u i b) := by
    have := hC.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    refine (congrFun (congrFun this a) b).trans ?_
    rw [Matrix.mul_apply, ← e.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.star_apply, Function.comp, σ, u, RCLike.ofReal_real_eq_id, id, star_trivial]
    ring
  have sq_sum (J : Finset (Fin N)) : ∑ a, ∑ b, (∑ i ∈ J, σ i * (u i a * u i b)) ^ 2 = ∑ i ∈ J, σ i ^ 2 := by
    calc _ = ∑ i ∈ J, ∑ j ∈ J, σ i * σ j * ((∑ a, u i a * u j a) * ∑ b, u i b * u j b) := by
          have x (a b : ι) : (∑ i ∈ J, σ i * (u i a * u i b)) ^ 2 = ∑ i ∈ J, ∑ j ∈ J, σ i * (u i a * u i b) * (σ j * (u j a * u j b)) := by rw [sq, sum_mul_sum]
          have y (i j : Fin N) : σ i * σ j * ((∑ a, u i a * u j a) * ∑ b, u i b * u j b) = ∑ a, ∑ b, σ i * (u i a * u i b) * (σ j * (u j a * u j b)) := by
            rw [sum_mul_sum, mul_sum]
            exact sum_congr rfl fun a _ => by rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
          simp only [x, y]
          rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
      _ = _ := by simp only [orth]; exact sum_congr rfl fun i hi => by simp [hi, sq]
  have tr : C.trace = ∑ i, σ i := by
    simp only [Matrix.trace, Matrix.diag, spec]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← mul_sum, orth]; simp
  have fr : ∑ i, ∑ j, C i j ^ 2 = ∑ i, σ i ^ 2 := by simp only [spec]; exact sq_sum univ
  refine ⟨fun m a j => if c : (j : ℕ) < N then σ ⟨j, c⟩ * u ⟨j, c⟩ a else 0, fun m a j => if c : (j : ℕ) < N then u ⟨j, c⟩ a else 0, fun M => ?_⟩
  have err (m : ℕ) (a b : ι) : C a b - (fun j : Fin m => if c : (j : ℕ) < N then σ ⟨j, c⟩ * u ⟨j, c⟩ a else 0) ⬝ᵥ (fun j : Fin m => if c : (j : ℕ) < N then u ⟨j, c⟩ b else 0) = ∑ i : Fin N with m ≤ i.val, σ i * (u i a * u i b) := by
    have : (fun j : Fin m => if c : (j : ℕ) < N then σ ⟨j, c⟩ * u ⟨j, c⟩ a else 0) ⬝ᵥ (fun j : Fin m => if c : (j : ℕ) < N then u ⟨j, c⟩ b else 0) = ∑ i : Fin N with ¬m ≤ i.val, σ i * (u i a * u i b) := by
      refine sum_bij_ne_zero (fun j _ h => ⟨j, by by_contra c; simp [c] at h⟩) (fun j _ _ => by simp) (fun j _ _ j' _ _ h => Fin.ext (by simpa using h)) (fun i hi nz => ⟨⟨i, not_le.1 (mem_filter.1 hi).2⟩, mem_univ _, ?_, rfl⟩) fun j _ h => ?_
      · beta_reduce; rw [dif_pos i.2, dif_pos i.2, mul_assoc]; exact nz
      · have c : (j : ℕ) < N := by by_contra c; simp [c] at h
        simp [c, mul_assoc]
    rw [this, spec, ← sum_filter_add_sum_filter_not univ fun i : Fin N => m ≤ (i : ℕ)]; ring
  have := sum_tails_le h0 anti M
  rw [← tr, ← fr] at this
  calc _ = (∑ m ∈ range M, ∑ i : Fin N with m + 1 ≤ i.val, σ i ^ 2) / N ^ 2 := by
        rw [sum_div]; refine sum_congr rfl fun m _ => ?_
        unfold pairError; congr 1; rw [← sq_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [← err (m + 1) a b]
    _ ≤ (C.trace ^ 2 - ∑ i, ∑ j, C i j ^ 2) / 2 / N ^ 2 := div_le_div_of_nonneg_right this (by positivity)
    _ = _ := by rw [div_div]

end AISafetyAtlas.Learning.CovarianceSketch

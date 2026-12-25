module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.ConfluentVandermonde
public import PaperLib.Probability.RandomMatrixUniversality.BBP.TridiagonalMoments
public import PaperLib.Probability.RandomMatrixUniversality.BBP.WishartBidiagonal

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Domains, Laguerre Weights, and Tridiagonal Spectral Bijection

This module defines the positive orthant, ordered Weyl chamber, and symmetric Laguerre β-ensemble
weights (`laguerreBetaWeight`, `laguerreLUEWeight`, `laguerreLOEWeight`), and proves the exact
bijection between the images of `abToMoments ∘ xyToAB` on `posOrthant (2 * m + 1)` and
`lamQToMoments` on `lamQDomain m` via the real spectral theorem, Lanczos `gramSchmidtNormed`
tridiagonalization, and elementary tridiagonal Cholesky factorization.

## Main declarations

* `ProbabilityTheory.posOrthant`, `ProbabilityTheory.orderedPosChamber`,
  `ProbabilityTheory.laguerreBetaWeight`, `ProbabilityTheory.laguerreLUEWeight`,
  `ProbabilityTheory.laguerreLOEWeight`: domains and symmetric Laguerre β-ensemble weights.
* `ProbabilityTheory.xyToMoments_spectral_data`,
  `ProbabilityTheory.image_xyToMoments_eq_image_lamQToMoments`: forward spectral invariants and
  exact image equality for the Dumitriu--Edelman change of variables.
-/

public section

noncomputable section

open Complex Filter Finset Function InnerProductSpace MeasureTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace ProbabilityTheory

/-! ### Domains and Laguerre β-ensemble weights -/

section DomainsAndWeights

/-- Strictly positive orthant `{x : Fin n → ℝ | ∀ i, 0 < x i}`. -/
def posOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, 0 < x i}

/-- Definitional characterization of `ProbabilityTheory.posOrthant`. -/
@[simp]
theorem mem_posOrthant {n : ℕ} {x : Fin n → ℝ} :
    x ∈ posOrthant n ↔ ∀ i : Fin n, 0 < x i := Iff.rfl

/-- Strictly increasing positive Weyl chamber `{x : Fin n → ℝ | (∀ i, 0 < x i) ∧ StrictMono x}`. -/
def orderedPosChamber (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin n, 0 < x i) ∧ StrictMono x}

/-- Definitional characterization of `ProbabilityTheory.orderedPosChamber`. -/
@[simp]
theorem mem_orderedPosChamber {n : ℕ} {x : Fin n → ℝ} :
    x ∈ orderedPosChamber n ↔ (∀ i : Fin n, 0 < x i) ∧ StrictMono x := Iff.rfl

/-- Symmetric Laguerre β-ensemble unnormalized joint eigenvalue weight on `(0, ∞)^n`:
`∏ i, x_i^{β(d+1)/2 - 1} exp(-x_i / 2) * (∏_{i < j} |x_j - x_i|)^β`. -/
def laguerreBetaWeight (β d : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, (x i) ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) / 2 - 1) * Real.exp (-(x i) / 2)) *
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x j - x i|) ^ β

/-- Definitional expansion of `ProbabilityTheory.laguerreBetaWeight`. -/
theorem laguerreBetaWeight_def (β d : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    laguerreBetaWeight β d x =
      (∏ i : Fin n, (x i) ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) / 2 - 1) * Real.exp (-(x i) / 2)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x j - x i|) ^ β := (rfl)

/-- Standard complex Laguerre / LUE (`β = 2`) unnormalized joint eigenvalue weight on `(0, ∞)^n`:
`(∏ i, x_i^d exp(-x_i)) * ∏_{i < j} (x_j - x_i)^2`. -/
def laguerreLUEWeight (d : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, (x i) ^ d * Real.exp (-(x i))) *
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2)

/-- Definitional expansion of `ProbabilityTheory.laguerreLUEWeight`. -/
theorem laguerreLUEWeight_def (d : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    laguerreLUEWeight d x =
      (∏ i : Fin n, (x i) ^ d * Real.exp (-(x i))) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2) := (rfl)

/-- Standard real Laguerre / LOE (`β = 1`) unnormalized joint eigenvalue weight on `(0, ∞)^n`:
`(∏ i, x_i^{(d-1)/2} exp(-x_i / 2)) * ∏_{i < j} |x_j - x_i|`. -/
def laguerreLOEWeight (d : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, (x i) ^ (((d : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)) *
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x j - x i|)

/-- Definitional expansion of `ProbabilityTheory.laguerreLOEWeight`. -/
theorem laguerreLOEWeight_def (d : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    laguerreLOEWeight d x =
      (∏ i : Fin n, (x i) ^ (((d : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x j - x i|) := (rfl)

/-- `posOrthant n` is measurable. -/
theorem measurableSet_posOrthant (n : ℕ) : MeasurableSet (posOrthant n) := by
  have heq : posOrthant n = ⋂ i : Fin n, {x : Fin n → ℝ | 0 < x i} := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_lt measurable_const (measurable_pi_apply i)

/-- `orderedPosChamber n` is measurable. -/
theorem measurableSet_orderedPosChamber (n : ℕ) : MeasurableSet (orderedPosChamber n) := by
  have heq : orderedPosChamber n =
      posOrthant n ∩ ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {x : Fin n → ℝ | x i < x j} := by
    ext x
    simp only [mem_orderedPosChamber, Set.mem_inter_iff, mem_posOrthant, Set.mem_iInter,
      Set.mem_ofPred, StrictMono]
  rw [heq]
  exact (measurableSet_posOrthant n).inter <| MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

/-- `lamQDomain m` is measurable. -/
theorem measurableSet_lamQDomain (m : ℕ) : MeasurableSet (lamQDomain m) := by
  have h1 : MeasurableSet {v : Fin (2 * m + 1) → ℝ | 0 < unpackLam v 0} := by
    simp_rw [unpackLam_def]
    exact measurableSet_lt measurable_const (measurable_pi_apply _)
  have h2 : MeasurableSet {v : Fin (2 * m + 1) → ℝ | StrictMono (unpackLam v)} := by
    have heq : {v : Fin (2 * m + 1) → ℝ | StrictMono (unpackLam v)} =
        ⋂ (i : Fin (m + 1)) (j : Fin (m + 1)) (_ : i < j),
          {v : Fin (2 * m + 1) → ℝ | unpackLam v i < unpackLam v j} := by
      ext v; simp [StrictMono]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ ?_
    simp_rw [unpackLam_def]
    exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have h3 : MeasurableSet {v : Fin (2 * m + 1) → ℝ | ∀ j : Fin (m + 1), 0 < qFull v j} := by
    have heq : {v : Fin (2 * m + 1) → ℝ | ∀ j : Fin (m + 1), 0 < qFull v j} =
        ⋂ j : Fin (m + 1), {v : Fin (2 * m + 1) → ℝ | 0 < qFull v j} := by
      ext v; simp
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [qFull_last, unpackQ_def]
      exact measurable_const.sub (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply _)
    · simp only [qFull_castSucc, unpackQ_def]
      exact measurable_pi_apply _
  have heq : lamQDomain m =
      {v : Fin (2 * m + 1) → ℝ | 0 < unpackLam v 0} ∩
        ({v : Fin (2 * m + 1) → ℝ | StrictMono (unpackLam v)} ∩
          {v : Fin (2 * m + 1) → ℝ | ∀ j : Fin (m + 1), 0 < qFull v j}) := by
    ext v
    simp only [mem_lamQDomain, Set.mem_inter_iff, Set.mem_ofPred]
  rw [heq]
  exact h1.inter (h2.inter h3)

/-- `laguerreBetaWeight β d` is measurable. -/
theorem measurable_laguerreBetaWeight (β d n : ℕ) :
    Measurable (laguerreBetaWeight β d (n := n)) := by
  unfold laguerreBetaWeight
  refine Measurable.mul ?_ ?_
  · refine Finset.measurable_prod _ fun i _ ↦ Measurable.mul ?_ ?_
    · exact (measurable_pi_apply i).pow_const _
    · exact Real.measurable_exp.comp ((measurable_pi_apply i).neg.div_const 2)
  · refine (Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦ ?_).pow_const β
    exact continuous_abs.measurable.comp ((measurable_pi_apply j).sub (measurable_pi_apply i))

/-- `laguerreBetaWeight β d` is nonnegative on `posOrthant n`. -/
theorem laguerreBetaWeight_nonneg {β d n : ℕ} {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    0 ≤ laguerreBetaWeight β d x := by
  unfold laguerreBetaWeight
  refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ mul_nonneg ?_ (Real.exp_pos _).le) ?_
  · exact Real.rpow_nonneg (hx i).le _
  · exact pow_nonneg (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ abs_nonneg _) _

/-- `laguerreBetaWeight β d` is strictly positive on `orderedPosChamber n`. -/
theorem laguerreBetaWeight_pos_of_ordered {β d n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ orderedPosChamber n) : 0 < laguerreBetaWeight β d x := by
  unfold laguerreBetaWeight
  refine mul_pos (Finset.prod_pos fun i _ ↦ mul_pos ?_ (Real.exp_pos _)) ?_
  · exact Real.rpow_pos_of_pos (hx.1 i) _
  · refine pow_pos (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_) _
    exact abs_pos.mpr (sub_pos.mpr (hx.2 (Finset.mem_Ioi.mp hj))).ne'

/-- On `orderedPosChamber n`, the absolute Vandermonde product equals `bbpVandermondeP x`. -/
theorem abs_vandermonde_eq_of_ordered {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x j - x i|) = bbpVandermondeP x := by
  rw [vandermondeProd_def]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
  exact abs_of_pos (sub_pos.mpr (hx (Finset.mem_Ioi.mp hj)))

private lemma abs_vandermonde_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x (σ j) - x (σ i)|) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x j - x i| := by
  have hsplit : ∀ f : Fin n → ℝ,
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |f j - f i|) ^ 2 =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |f j - f i| := fun f ↦ by
    have hlt : ∏ i : Fin n, ∏ j ∈ Finset.Iio i, |f j - f i| =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |f j - f i| := by
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_nbij (fun p : Σ _ : Fin n, Fin n ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
          true_and] at hp ⊢
        exact hp
      · cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Sigma.ext h.2 (heq_of_eq h.1)
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi,
          true_and] at hq
        exact ⟨⟨q.2, q.1⟩, by
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and]
          exact hq, rfl⟩
      · simp only [abs_sub_comm]
    have herase : ∀ i : Fin n,
        Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := fun i ↦ by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt]
    have hdisj : ∀ i : Fin n, Disjoint (Finset.Iio i) (Finset.Ioi i) := fun i ↦
      Finset.disjoint_left.mpr fun j h1 h2 ↦
        not_lt_of_gt (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
    simp_rw [herase, Finset.prod_union (hdisj _), Finset.prod_mul_distrib, hlt, sq]
  have hsq : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x (σ j) - x (σ i)|) ^ 2 =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |x (σ j) - x (σ i)| := hsplit (x ∘ σ)
  have hsq' : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x j - x i|) ^ 2 =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |x j - x i| := hsplit x
  have hperm : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |x (σ j) - x (σ i)| =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |x j - x i| := by
    rw [← Equiv.prod_comp σ (fun i ↦ ∏ j ∈ Finset.univ.erase i, |x j - x i|)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine Finset.prod_nbij (fun j ↦ σ j)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨σ.injective.ne (Finset.mem_erase.mp hj).1,
        Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun k hk ↦ ⟨σ.symm k, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (by rw [← h, Equiv.apply_symm_apply]),
          Finset.mem_univ _⟩, Equiv.apply_symm_apply σ k⟩)
      (fun _ _ ↦ rfl)
  have hnonneg1 : 0 ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x (σ j) - x (σ i)| :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
  have hnonneg2 : 0 ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x j - x i| :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith [hsq.trans (hperm.trans hsq'.symm)]

/-- `laguerreBetaWeight β d` is permutation-invariant. -/
theorem laguerreBetaWeight_comp_perm (β d : ℕ) {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    laguerreBetaWeight β d (x ∘ σ) = laguerreBetaWeight β d x := by
  unfold laguerreBetaWeight
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ (fun i ↦ (x i) ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) / 2 - 1) *
      Real.exp (-(x i) / 2)), abs_vandermonde_comp_perm]

/-- At `β = 1`, `laguerreBetaWeight 1 d` equals `laguerreLOEWeight d`. -/
theorem laguerreBetaWeight_one (d : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    laguerreBetaWeight 1 d x = laguerreLOEWeight d x := by
  unfold laguerreBetaWeight laguerreLOEWeight
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 2
    push_cast
    ring
  · rw [pow_one]

/-- At `β = 2`, scaling coordinates by `2` converts `laguerreBetaWeight 2 d` into
`laguerreLUEWeight d` up to an explicit power of `2`. -/
theorem laguerreBetaWeight_two_smul (d : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    laguerreBetaWeight 2 d (fun i ↦ 2 * x i) =
      (2 : ℝ) ^ (n * d + n * (n - 1)) * laguerreLUEWeight d x := by
  unfold laguerreBetaWeight laguerreLUEWeight
  have hexp : ∀ i : Fin n,
      (2 * x i) ^ ((2 : ℝ) * ((d + 1 : ℕ) : ℝ) / 2 - 1) * Real.exp (-(2 * x i) / 2) =
        (2 : ℝ) ^ d * ((x i) ^ d * Real.exp (-x i)) := fun i ↦ by
    have hpow : ((2 : ℝ) * ((d + 1 : ℕ) : ℝ) / 2 - 1) = (d : ℝ) := by push_cast; ring
    rw [hpow, Real.rpow_natCast, mul_pow, show -(2 * x i) / 2 = -x i by ring]
    ring
  have hprod1 : ∏ i : Fin n,
        (2 * x i) ^ ((2 : ℝ) * ((d + 1 : ℕ) : ℝ) / 2 - 1) * Real.exp (-(2 * x i) / 2) =
      (2 : ℝ) ^ (n * d) * ∏ i : Fin n, (x i) ^ d * Real.exp (-x i) := by
    simp_rw [hexp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm n d]
  have hvand : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |2 * x j - 2 * x i|) ^ 2 =
      (2 : ℝ) ^ (n * (n - 1)) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2 := by
    have hsum_nat : ∀ k : ℕ, 2 * ∑ i : Fin k, (k - 1 - i.val) = k * (k - 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_cancel]
          have hstep : ∑ i : Fin k, (k - (i.val + 1)) = ∑ i : Fin k, (k - 1 - i.val) :=
            Finset.sum_congr rfl fun i _ ↦ by omega
          rw [hstep, mul_add, ih]
          cases k with
          | zero => simp
          | succ k' =>
              simp only [Nat.add_sub_cancel]
              ring
    have hcard : ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := by
      have h2 : 2 * ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) := by
        have hioi : ∀ i : Fin n, (Finset.Ioi i).card = n - 1 - i.val := fun i ↦ by
          have : Finset.Ioi i = (Finset.univ : Finset (Fin n)).filter (fun j ↦ i.val < j.val) := by
            ext j
            simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          rw [this]
          have hbij : ((Finset.univ : Finset (Fin n)).filter (fun j ↦ i.val < j.val)).card =
              (Finset.Ioo i.val n).card := by
            refine Finset.card_bij (fun j _ ↦ j.val)
              (fun j hj ↦ Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun k hk ↦ ⟨⟨k, (Finset.mem_Ioo.mp hk).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioo.mp hk).1⟩, rfl⟩)
          rw [hbij, Nat.card_Ioo]; omega
        simp_rw [hioi]
        exact hsum_nat n
      omega
    have heven : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k - 1), by rw [show k + k = 2 * k by omega, mul_assoc]⟩
      · exact ⟨(2 * k + 1) * k, by simp; ring⟩
    have hfactor : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
        |2 * x j - 2 * x i| ^ 2 = (2 : ℝ) ^ 2 * (x j - x i) ^ 2 := fun i j _ ↦ by
      rw [sq_abs, show 2 * x j - 2 * x i = 2 * (x j - x i) by ring, mul_pow]
    simp_rw [← Finset.prod_pow]
    calc ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |2 * x j - 2 * x i| ^ 2
        = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((2 : ℝ) ^ 2 * (x j - x i) ^ 2) :=
          Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ hfactor i j hj
      _ = (∏ i : Fin n, (2 : ℝ) ^ (2 * (Finset.Ioi i).card)) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2 := by
          simp_rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]
      _ = (2 : ℝ) ^ (2 * ∑ i : Fin n, (Finset.Ioi i).card) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2 := by
          rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
      _ = (2 : ℝ) ^ (n * (n - 1)) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2 := by
          rw [hcard, Nat.mul_div_cancel' heven]
  dsimp only
  simp only [Nat.cast_ofNat]
  rw [hprod1, hvand, pow_add]
  ring

end DomainsAndWeights

/-! ### Spectral bijection between bidiagonal positive orthant and `lamQDomain` -/

section SpectralBijection

private lemma isHermitian_triMatrix {m : ℕ} (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) :
    (triMatrix a b).IsHermitian := by
  change (triMatrix a b)ᴴ = triMatrix a b
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, triMatrix_transpose]

private lemma bidiagMatrix_real_mul_transpose {m : ℕ}
    (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) :
    bidiagMatrix (𝕜 := ℝ) x y * (bidiagMatrix (𝕜 := ℝ) x y)ᵀ =
      triMatrix (bidiagDiag x y) (bidiagSubdiag x y) := by
  have hC := map_ofReal_triMatrix_bidiag x y
  have hB : ∀ p q : Fin (m + 1),
      (bidiagMatrix (𝕜 := ℝ) x y p q : ℂ) = bidiagMatrix (𝕜 := ℂ) x y p q := fun p q ↦ by
    simp only [bidiagMatrix_def, Matrix.of_apply]
    split_ifs <;> simp
  ext i j
  apply Complex.ofReal_injective
  have hij := congr_fun (congr_fun hC i) j
  simp only [Matrix.map_apply, bidiagGram_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply] at hij ⊢
  rw [hij]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hB i k, ← hB j k, Complex.star_def, Complex.conj_ofReal]

private lemma det_bidiagMatrix_real {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) :
    (bidiagMatrix (𝕜 := ℝ) x y).det = ∏ i : Fin (m + 1), x i := by
  have hlow : (bidiagMatrix (𝕜 := ℝ) x y).IsLowerTriangular := fun i j hlt ↦ by
    have h1 : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
    have h2 : ¬ (j.val + 1 = i.val) := by have : i.val < j.val := hlt; omega
    simp [bidiagMatrix_def, h1, h2]
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  exact Finset.prod_congr rfl fun i _ ↦ bidiagMatrix_apply_diag x y i

private lemma triMatrix_eigenvector_zero_ne_zero {m : ℕ} {a : Fin (m + 1) → ℝ} {b : Fin m → ℝ}
    (hb : ∀ j : Fin m, 0 < b j) {v : Fin (m + 1) → ℝ} {μ : ℝ}
    (hev : triMatrix a b *ᵥ v = μ • v) (hv0 : v 0 = 0) : v = 0 := by
  have hcoord : ∀ k (hk : k < m + 1), v ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        cases k with
        | zero => exact hv0
        | succ r =>
            have hrm : r < m := by omega
            have hrow := congr_fun hev ⟨r, by omega⟩
            rw [triMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
            simp only [hrm, ↓reduceDIte] at hrow
            have hr0 : v ⟨r, by omega⟩ = 0 := ih r (by omega) (by omega)
            have hprev : (if h : 0 < r then
                b ⟨r - 1, by omega⟩ * v ⟨r - 1, by omega⟩ else 0) = 0 := by
              split_ifs with hpos
              · rw [ih (r - 1) (by omega) (by omega), mul_zero]
              · rfl
            rw [hprev, hr0, mul_zero, add_zero, zero_add, mul_zero] at hrow
            exact (mul_eq_zero.mp hrow).resolve_left (hb ⟨r, hrm⟩).ne'
  exact funext fun i ↦ hcoord i.val i.isLt

private lemma eigenvalues₀_map_ofReal_eq_rev {m : ℕ} {T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {lam : Fin (m + 1) → ℝ} (hlam : StrictMono lam)
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hUtU : Uᵀ * U = 1) (hT : T = U * Matrix.diagonal lam * Uᵀ)
    (hTC : (T.map Complex.ofReal).IsHermitian) :
    ∀ i : Fin (m + 1), hTC.eigenvalues₀ ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩ =
      lam (Fin.rev i) := by
  let UC : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := U.map Complex.ofReal
  have hUC_mul : UCᴴ * UC = 1 := by
    ext i j
    have hij := congr_fun (congr_fun hUtU i) j
    simp only [UC, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply] at hij ⊢
    have hsum : ∑ k : Fin (m + 1), (U k i : ℂ) * (U k j : ℂ) =
        ((∑ k : Fin (m + 1), U k i * U k j : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    rw [show (∑ x : Fin (m + 1), (U x i : ℂ) * (U x j : ℂ)) =
        ((∑ x : Fin (m + 1), U x i * U x j : ℝ) : ℂ) from hsum, hij]
    split_ifs <;> simp
  have hTC_eq : T.map Complex.ofReal =
      UC * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * UCᴴ := by
    ext i j
    have hij := congr_fun (congr_fun hT i) j
    simp only [UC, Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.conj_ofReal] at hij ⊢
    rw [hij]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    simp only [mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp
  have hchar : (T.map Complex.ofReal).charpoly =
      ∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (lam j : ℂ)) := by
    rw [hTC_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUC_mul, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hroots : (T.map Complex.ofReal).charpoly.roots =
      Multiset.map (fun j : Fin (m + 1) ↦ (lam j : ℂ)) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hmult := hTC.roots_charpoly_eq_eigenvalues₀.symm.trans hroots
  have hre := congr_arg (Multiset.map (RCLike.re (K := ℂ))) hmult
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] at hre
  have hlam_re : (fun x : Fin (m + 1) ↦ RCLike.re (lam x : ℂ)) = lam :=
    funext fun x ↦ Complex.ofReal_re (lam x)
  rw [hlam_re] at hre
  let eigVec : Fin (m + 1) → ℝ := fun i ↦
    hTC.eigenvalues₀ ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩
  have hlist1 : Multiset.map hTC.eigenvalues₀ Finset.univ.val = ↑(List.ofFn eigVec) := by
    rw [Fin.univ_val_map]
    congr 1
    exact List.ext_getElem (by simp) fun k hk1 _ ↦ by simp only [List.getElem_ofFn, eigVec]
  have hlist2 : Multiset.map lam Finset.univ.val = ↑(List.ofFn (fun i : Fin (m + 1) ↦
      lam (Fin.rev i))) := by
    rw [Fin.univ_val_map]
    have hperm : List.Perm (List.ofFn lam) (List.ofFn (fun i : Fin (m + 1) ↦ lam (Fin.rev i))) := by
      have : List.ofFn (fun i : Fin (m + 1) ↦ lam (Fin.rev i)) = (List.ofFn lam).reverse := by
        refine List.ext_getElem (by simp) fun k hk1 _ ↦ ?_
        simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, Fin.rev]
        congr 1
        exact Fin.ext (by dsimp only; omega)
      rw [this]
      exact (List.reverse_perm _).symm
    exact Quotient.sound hperm
  rw [hlist1, hlist2] at hre
  have hperm : List.Perm (List.ofFn eigVec) (List.ofFn (fun i : Fin (m + 1) ↦ lam (Fin.rev i))) :=
    Quotient.exact hre
  have hpw1 : (List.ofFn eigVec).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun a b hab ↦ hTC.eigenvalues₀_antitone (by exact hab.le)
  have hpw2 : (List.ofFn (fun i : Fin (m + 1) ↦ lam (Fin.rev i))).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun a b hab ↦ (hlam (Fin.rev_lt_rev.mpr hab)).le
  have hsort : List.ofFn eigVec = List.ofFn (fun i : Fin (m + 1) ↦ lam (Fin.rev i)) :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) hpw1 hpw2
  intro i
  exact congr_fun (List.ofFn_inj.mp hsort) i

/-- Forward spectral map from positive bidiagonal entries to `lamQDomain m`, preserving
moments, eigenvalues, determinant, trace, and Krylov determinant. -/
theorem xyToMoments_spectral_data {m : ℕ} {v : Fin (2 * m + 1) → ℝ}
    (hv : v ∈ posOrthant (2 * m + 1)) :
    ∃ u ∈ lamQDomain m,
      abToMoments (xyToAB v) = lamQToMoments u ∧
      (∀ i : Fin (m + 1),
        (isHermitian_bidiagGram (unpackEven v) (unpackOdd v)).eigenvalues₀
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩ =
          unpackLam u (Fin.rev i)) ∧
      (∏ j : Fin (m + 1), unpackLam u j) = (∏ i : Fin (m + 1), unpackEven v i ^ 2) ∧
      (∑ j : Fin (m + 1), unpackLam u j) =
        (∑ i : Fin (m + 1), unpackEven v i ^ 2) + (∑ j : Fin m, unpackOdd v j ^ 2) ∧
      (krylovMatrix (xyToAB v)).det =
        (∏ j : Fin (m + 1), Real.sqrt (qFull u j)) * bbpVandermondeP (unpackLam u) := by
  set x : Fin (m + 1) → ℝ := unpackEven v
  set y : Fin m → ℝ := unpackOdd v
  have hx_pos : ∀ i : Fin (m + 1), 0 < x i := fun i ↦ by
    rw [show x i = v ⟨2 * i.val, by omega⟩ from unpackEven_def v i]
    exact hv ⟨2 * i.val, by omega⟩
  have hy_pos : ∀ j : Fin m, 0 < y j := fun j ↦ by
    rw [show y j = v ⟨2 * j.val + 1, by omega⟩ from unpackOdd_def v j]
    exact hv ⟨2 * j.val + 1, by omega⟩
  have ha_eq : unpackEven (xyToAB v) = bidiagDiag x y := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [unpackEven_def, Fin.val_zero, mul_zero, bidiagDiag_def, Fin.cases_zero, x]
      exact xyToAB_zero v
    · simp only [unpackEven_def, bidiagDiag_def, Fin.cases_succ, x, y, unpackOdd_def]
      exact xyToAB_even_succ v j
  have hb_eq : unpackOdd (xyToAB v) = bidiagSubdiag x y := by
    funext j
    simp only [unpackOdd_def, bidiagSubdiag_def, x, y, unpackEven_def]
    exact xyToAB_odd v j
  set a := unpackEven (xyToAB v)
  set b := unpackOdd (xyToAB v)
  have hb_pos : ∀ j : Fin m, 0 < b j := fun j ↦ by
    rw [hb_eq, bidiagSubdiag_def]; exact mul_pos (hx_pos j.castSucc) (hy_pos j)
  set T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := triMatrix a b
  have hT_herm : T.IsHermitian := isHermitian_triMatrix a b
  have hT_gram : T = bidiagMatrix (𝕜 := ℝ) x y * (bidiagMatrix (𝕜 := ℝ) x y)ᵀ := by
    rw [bidiagMatrix_real_mul_transpose, ← ha_eq, ← hb_eq]
  let eCard : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1) :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let σ : Fin (m + 1) ≃ Fin (m + 1) :=
    (finCongr (Fintype.card_fin (m + 1)).symm).trans ((Equiv.ofBijective Fin.rev
      ⟨Fin.rev_injective, Fin.rev_surjective⟩).trans eCard)
  let lam : Fin (m + 1) → ℝ := fun j ↦ hT_herm.eigenvalues (σ j)
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ (hT_herm.eigenvectorBasis (σ j)).ofLp i
  have hlam_eq : ∀ j : Fin (m + 1),
      lam j = hT_herm.eigenvalues₀ ((finCongr (Fintype.card_fin (m + 1)).symm j).rev) := fun j ↦ by
    simp only [lam, Matrix.IsHermitian.eigenvalues, σ, eCard, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    rfl
  have hlam_mono : Monotone lam := fun i j hij ↦ by
    rw [hlam_eq i, hlam_eq j]
    exact hT_herm.eigenvalues₀_antitone (Fin.rev_le_rev.mpr (by exact hij))
  have hU_col_ev : ∀ j : Fin (m + 1), T *ᵥ (fun i ↦ U i j) = lam j • (fun i ↦ U i j) := fun j ↦
    hT_herm.mulVec_eigenvectorBasis (σ j)
  have hU_orth : Uᵀ * U = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have hinner : ∑ i : Fin (m + 1), (hT_herm.eigenvectorBasis (σ j)).ofLp i *
        (hT_herm.eigenvectorBasis (σ k)).ofLp i =
        ⟪hT_herm.eigenvectorBasis (σ j), hT_herm.eigenvectorBasis (σ k)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    rw [hinner, orthonormal_iff_ite.mp hT_herm.eigenvectorBasis.orthonormal]
    simp only [σ.injective.eq_iff]
  have hU_orth' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU_orth
  have hT_diag : T = U * Matrix.diagonal lam * Uᵀ := by
    have hmul : T * U = U * Matrix.diagonal lam := by
      ext i j
      have h1 : (T * U) i j = (T *ᵥ (fun r ↦ U r j)) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [h1, hU_col_ev j, Pi.smul_apply, smul_eq_mul, Matrix.mul_diagonal, mul_comm]
    calc T = T * (U * Uᵀ) := by rw [hU_orth', Matrix.mul_one]
      _ = (T * U) * Uᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = U * Matrix.diagonal lam * Uᵀ := by rw [hmul]
  have hU0_ne : ∀ j : Fin (m + 1), U 0 j ≠ 0 := fun j h0 ↦ by
    have hzero := triMatrix_eigenvector_zero_ne_zero hb_pos (hU_col_ev j) h0
    have hnorm := hT_herm.eigenvectorBasis.orthonormal.1 (σ j)
    have : hT_herm.eigenvectorBasis (σ j) = 0 := by
      ext i; exact congr_fun hzero i
    rw [this, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hlam_strict : StrictMono lam := hlam_mono.strictMono_of_injective fun j₁ j₂ heq ↦ by
    by_contra hne
    let w : Fin (m + 1) → ℝ := (U 0 j₂) • (fun i ↦ U i j₁) - (U 0 j₁) • (fun i ↦ U i j₂)
    have hw_ev : T *ᵥ w = lam j₁ • w := by
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hU_col_ev j₁, hU_col_ev j₂, heq]
      ext i; simp; ring
    have hw0 : w 0 = 0 := by simp [w]; ring
    have hw_zero := triMatrix_eigenvector_zero_ne_zero hb_pos hw_ev hw0
    have hdot : (fun i ↦ U i j₁) ⬝ᵥ w = U 0 j₂ := by
      have h11 : (Uᵀ * U) j₁ j₁ = 1 := by rw [hU_orth]; simp
      have h12 : (Uᵀ * U) j₁ j₂ = 0 := by rw [hU_orth]; simp [hne]
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at h11 h12
      simp only [w, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib]
      have s1 : ∑ i : Fin (m + 1), U i j₁ * (U 0 j₂ * U i j₁) = U 0 j₂ := by
        calc ∑ i, U i j₁ * (U 0 j₂ * U i j₁) = U 0 j₂ * ∑ i, U i j₁ * U i j₁ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = U 0 j₂ := by rw [h11, mul_one]
      have s2 : ∑ i : Fin (m + 1), U i j₁ * (U 0 j₁ * U i j₂) = 0 := by
        calc ∑ i, U i j₁ * (U 0 j₁ * U i j₂) = U 0 j₁ * ∑ i, U i j₁ * U i j₂ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [h12, mul_zero]
      rw [s1, s2, sub_zero]
    rw [hw_zero, dotProduct_zero] at hdot
    exact hU0_ne j₂ hdot.symm
  have hlam_nonneg : ∀ j : Fin (m + 1), 0 ≤ lam j := fun j ↦ by
    have h11 : (Uᵀ * U) j j = 1 := by rw [hU_orth]; simp
    have hquad : (fun i ↦ U i j) ⬝ᵥ (T *ᵥ (fun i ↦ U i j)) = lam j := by
      rw [hU_col_ev j, dotProduct_smul, smul_eq_mul]
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at h11
      change lam j * ∑ i, U i j * U i j = lam j
      rw [h11, mul_one]
    rw [← hquad, hT_gram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  have hdetT : T.det = ∏ i : Fin (m + 1), x i ^ 2 := by
    rw [hT_gram, Matrix.det_mul, Matrix.det_transpose, det_bidiagMatrix_real, ← sq, Finset.prod_pow]
  have hdet_lam : ∏ j : Fin (m + 1), lam j = ∏ i : Fin (m + 1), x i ^ 2 := by
    have hUdet : U.det ^ 2 = 1 := by
      have h := congr_arg Matrix.det hU_orth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      linarith [sq U.det]
    have hd : T.det = (∏ j : Fin (m + 1), lam j) * U.det ^ 2 := by
      rw [hT_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
      ring
    rw [hUdet, mul_one] at hd
    exact hd.symm.trans hdetT
  have hlam_pos : ∀ j : Fin (m + 1), 0 < lam j := fun j ↦ by
    have hprod_pos : 0 < ∏ k : Fin (m + 1), lam k := by
      rw [hdet_lam]; exact Finset.prod_pos fun i _ ↦ sq_pos_of_pos (hx_pos i)
    refine lt_of_le_of_ne (hlam_nonneg j) fun h0 ↦ ?_
    have : ∏ k : Fin (m + 1), lam k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) h0.symm
    linarith
  let u : Fin (2 * m + 1) → ℝ := fun k ↦
    if h : k.val < m + 1 then lam ⟨k.val, h⟩
    else (U 0 (⟨k.val - (m + 1), by omega⟩ : Fin m).castSucc) ^ 2
  have hunpackLam : unpackLam u = lam := by
    funext j
    simp only [unpackLam_def, u, j.isLt, ↓reduceDIte, Fin.eta]
  have hqSum : ∑ j : Fin (m + 1), (U 0 j) ^ 2 = 1 := by
    have h00 : (U * Uᵀ) 0 0 = 1 := by rw [hU_orth']; simp
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq] using h00
  have hqFull : ∀ j : Fin (m + 1), qFull u j = (U 0 j) ^ 2 := fun j ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [qFull_last]
      have hsub : ∑ i : Fin m, unpackQ u i = ∑ i : Fin m, (U 0 i.castSucc) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hnot : ¬ (m + 1 + i.val < m + 1) := by omega
          simp only [unpackQ_def, u, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [hsub]
      have := hqSum
      rw [Fin.sum_univ_castSucc] at this
      linarith
    · rw [qFull_castSucc]
      have hnot : ¬ (m + 1 + i.val < m + 1) := by omega
      simp only [unpackQ_def, u, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hu_mem : u ∈ lamQDomain m := by
    rw [mem_lamQDomain]
    refine ⟨?_, ?_, ?_⟩
    · rw [hunpackLam]; exact hlam_pos 0
    · rw [hunpackLam]; exact hlam_strict
    · intro j; rw [hqFull j]; exact sq_pos_of_ne_zero (hU0_ne j)
  have hTpow : ∀ k : ℕ, T ^ k = U * Matrix.diagonal (fun j ↦ lam j ^ k) * Uᵀ := by
    intro k
    induction k with
    | zero => simp [hU_orth']
    | succ k ih =>
        rw [pow_succ, ih, hT_diag]
        calc (U * Matrix.diagonal (fun j ↦ lam j ^ k) * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ)
            = U * Matrix.diagonal (fun j ↦ lam j ^ k) * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by
              simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun j ↦ lam j ^ k) * Matrix.diagonal lam) * Uᵀ := by
              rw [hU_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun j ↦ lam j ^ (k + 1)) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              simp_rw [← pow_succ]
  have hmom : abToMoments (xyToAB v) = lamQToMoments u := by
    funext k
    simp only [abToMoments_def, lamQToMoments_def, hunpackLam, hqFull]
    change (T ^ (k.val + 1)) 0 0 = ∑ j : Fin (m + 1), U 0 j ^ 2 * lam j ^ (k.val + 1)
    rw [hTpow (k.val + 1)]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have htrace : ∑ j : Fin (m + 1), unpackLam u j =
      (∑ i : Fin (m + 1), x i ^ 2) + (∑ j : Fin m, y j ^ 2) := by
    have htr1 : T.trace = ∑ j : Fin (m + 1), lam j := by
      rw [hT_diag, Matrix.trace_mul_cycle, hU_orth, Matrix.one_mul, Matrix.trace_diagonal]
    have htr2 : T.trace = ∑ i : Fin (m + 1), a i := by
      simp [Matrix.trace, Matrix.diag, T, triMatrix_apply_diag]
    have hsum_a : ∑ i : Fin (m + 1), a i =
        (∑ i : Fin (m + 1), x i ^ 2) + (∑ j : Fin m, y j ^ 2) := by
      rw [ha_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [bidiagDiag_def, Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib]
      ring
    rw [hunpackLam, ← htr1, htr2, hsum_a]
  have hkrylov : (krylovMatrix (xyToAB v)).det =
      (∏ j : Fin (m + 1), Real.sqrt (qFull u j)) * bbpVandermondeP (unpackLam u) := by
    have hKeq : krylovMatrix (xyToAB v) =
        U * Matrix.diagonal (fun j ↦ U 0 j) * Matrix.vandermonde lam := by
      ext i r
      simp only [krylovMatrix_def, Matrix.of_apply, triPowVec_def]
      change (T ^ r.val *ᵥ Pi.single 0 1) i = _
      rw [Matrix.mulVec_single_one, Matrix.col_apply, hTpow r.val]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Matrix.vandermonde_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hKpos : 0 < (krylovMatrix (xyToAB v)).det := by
      rw [det_krylovMatrix]
      exact Finset.prod_pos fun s _ ↦ pow_pos (hb_pos s) _
    have hUdet : |U.det| = 1 := by
      have h := congr_arg Matrix.det hU_orth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      have hsq : U.det ^ 2 = 1 := by linarith [sq U.det]
      nlinarith [sq_abs U.det, abs_nonneg U.det]
    have hVpos : 0 < bbpVandermondeP lam := vandermondeProd_pos_of_strictMono hlam_strict
    calc (krylovMatrix (xyToAB v)).det
        = |(krylovMatrix (xyToAB v)).det| := (abs_of_pos hKpos).symm
      _ = |U.det * (∏ j : Fin (m + 1), U 0 j) * (Matrix.vandermonde lam).det| := by
          rw [hKeq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      _ = |U.det| * (∏ j : Fin (m + 1), |U 0 j|) * |bbpVandermondeP lam| := by
          rw [abs_mul, abs_mul, Finset.abs_prod, vandermondeProd_eq_det]
      _ = (∏ j : Fin (m + 1), Real.sqrt (qFull u j)) * bbpVandermondeP (unpackLam u) := by
          rw [hUdet, one_mul, abs_of_pos hVpos, hunpackLam]
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ by rw [hqFull j, Real.sqrt_sq_eq_abs]
  have heigC : ∀ i : Fin (m + 1),
      (isHermitian_bidiagGram x y).eigenvalues₀
        ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩ = unpackLam u (Fin.rev i) := by
    have hmap : T.map Complex.ofReal = bidiagGram x y := by
      rw [show T = triMatrix (bidiagDiag x y) (bidiagSubdiag x y) by rw [← ha_eq, ← hb_eq]]
      exact map_ofReal_triMatrix_bidiag x y
    have hTC : (T.map Complex.ofReal).IsHermitian := hmap.symm ▸ isHermitian_bidiagGram x y
    intro i
    have h1 := eigenvalues₀_map_ofReal_eq_rev hlam_strict hU_orth hT_diag hTC i
    rw [hunpackLam]
    convert h1 using 2
    exact hmap.symm
  exact ⟨u, hu_mem, hmom, heigC, by rw [hunpackLam]; exact hdet_lam, htrace, hkrylov⟩

private lemma tridiag_cholesky_of_posDef {m : ℕ} {a : Fin (m + 1) → ℝ} {b : Fin m → ℝ}
    (hb : ∀ j : Fin m, 0 < b j)
    (hpd : ∀ z : Fin (m + 1) → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (triMatrix a b *ᵥ z)) :
    ∃ (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ),
      (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
      xyToAB (packXY x y) = packXY a b := by
  let xsq : ℕ → ℝ := fun k ↦ Nat.rec (a 0)
    (fun r prev ↦ if h : r < m then a ⟨r + 1, by omega⟩ - (b ⟨r, h⟩) ^ 2 / prev else 1) k
  have hxsq_zero : xsq 0 = a 0 := rfl
  have hxsq_succ : ∀ r (hr : r < m),
      xsq (r + 1) = a ⟨r + 1, by omega⟩ - (b ⟨r, hr⟩) ^ 2 / xsq r := fun r hr ↦ by
    simp only [xsq, hr, ↓reduceDIte]
  have hxsq_pos : ∀ k (hk : k < m + 1), 0 < xsq k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        cases k with
        | zero =>
            rw [hxsq_zero]
            have h0 : (Pi.single (M := fun _ ↦ ℝ) (0 : Fin (m + 1)) (1 : ℝ)) ≠ 0 := by
              intro h; have := congr_fun h 0; simp at this
            have hpos := hpd (Pi.single (M := fun _ ↦ ℝ) 0 1) h0
            simpa [Matrix.mulVec_single_one, dotProduct, Pi.single_apply,
              triMatrix_apply_diag] using hpos
        | succ r =>
            have hrm : r < m := by omega
            have hprev_pos : ∀ s (hs : s ≤ r), 0 < xsq s := fun s hs ↦
              ih s (by omega) (by omega)
            let z : Fin (m + 1) → ℝ := fun j ↦
              if j.val ≤ r + 1 then
                ∏ s ∈ Finset.Ico j.val (r + 1),
                  if hs : s < m then -(b ⟨s, hs⟩ / xsq s) else 0
              else 0
            have hz_top : z ⟨r + 1, hk⟩ = 1 := by simp [z]
            have hz_ne : z ≠ 0 := fun h ↦ by
              have := congr_fun h ⟨r + 1, hk⟩
              rw [hz_top] at this; exact one_ne_zero this
            have hz_rec : ∀ s (hs : s ≤ r),
                xsq s * z ⟨s, by omega⟩ + b ⟨s, by omega⟩ * z ⟨s + 1, by omega⟩ = 0 := by
              intro s hs
              have hle1 : s ≤ r + 1 := by omega
              have hle2 : s + 1 ≤ r + 1 := by omega
              have hsm : s < m := by omega
              have hIco : Finset.Ico s (r + 1) = insert s (Finset.Ico (s + 1) (r + 1)) := by
                ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              have hnotmem : s ∉ Finset.Ico (s + 1) (r + 1) := by simp
              have hz_step : z ⟨s, by omega⟩ =
                  -(b ⟨s, hsm⟩ / xsq s) * z ⟨s + 1, by omega⟩ := by
                simp only [z, hle1, hle2, ↓reduceIte, hIco, Finset.prod_insert hnotmem, hsm,
                  ↓reduceDIte]
              have hxs : xsq s ≠ 0 := (hprev_pos s hs).ne'
              rw [hz_step]
              field_simp [hxs]
              ring
            have hTz_zero : ∀ j : Fin (m + 1), j.val ≤ r → (triMatrix a b *ᵥ z) j = 0 := by
              intro j hj
              rw [triMatrix_mulVec_apply]
              have hjm : j.val < m := by omega
              simp only [hjm, ↓reduceDIte]
              by_cases hj0 : j.val = 0
              · have hj_eq : j = 0 := Fin.ext hj0
                subst hj_eq
                have hrec := hz_rec 0 (Nat.zero_le r)
                simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, ← hxsq_zero]
                exact hrec
              · have hjpos : 0 < j.val := by omega
                have hj1m : j.val - 1 < m := by omega
                have hsucc := hxsq_succ (j.val - 1) hj1m
                have hj_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin (m + 1)) = j :=
                  Fin.ext (by simp; omega)
                have h1 : j.val - 1 + 1 = j.val := by omega
                have ha_j : a j = xsq j.val + (b ⟨j.val - 1, hj1m⟩) ^ 2 / xsq (j.val - 1) := by
                  rw [hj_eq, h1] at hsucc
                  linarith
                have hrec1 := hz_rec (j.val - 1) (by omega)
                have hrec2 := hz_rec j.val hj
                have hxs : xsq (j.val - 1) ≠ 0 := (hprev_pos (j.val - 1) (by omega)).ne'
                simp only [hjpos, ↓reduceDIte]
                have hrec1' : xsq (j.val - 1) * z ⟨j.val - 1, by omega⟩ +
                    b ⟨j.val - 1, hj1m⟩ * z j = 0 := by
                  rwa [hj_eq] at hrec1
                have hrec2' : xsq j.val * z j + b ⟨j.val, hjm⟩ * z ⟨j.val + 1, by omega⟩ = 0 := by
                  simpa only [Fin.eta] using hrec2
                rw [ha_j]
                have hcomb : b ⟨j.val - 1, hj1m⟩ * z ⟨j.val - 1, by omega⟩ +
                    (xsq j.val + b ⟨j.val - 1, hj1m⟩ ^ 2 / xsq (j.val - 1)) * z j +
                    b ⟨j.val, hjm⟩ * z ⟨j.val + 1, by omega⟩ =
                    (b ⟨j.val - 1, hj1m⟩ / xsq (j.val - 1)) *
                      (xsq (j.val - 1) * z ⟨j.val - 1, by omega⟩ + b ⟨j.val - 1, hj1m⟩ * z j) +
                    (xsq j.val * z j + b ⟨j.val, hjm⟩ * z ⟨j.val + 1, by omega⟩) := by
                  field_simp [hxs]; ring
                rw [hcomb, hrec1', hrec2', mul_zero, add_zero]
            have hTz_top : (triMatrix a b *ᵥ z) ⟨r + 1, hk⟩ = xsq (r + 1) := by
              rw [triMatrix_mulVec_apply]
              have hpos : 0 < r + 1 := Nat.succ_pos r
              have hnext : (if h : r + 1 < m then
                  b ⟨r + 1, h⟩ * z ⟨r + 1 + 1, by omega⟩ else 0) = 0 := by
                split_ifs with hlt
                · have hnot : ¬ (r + 1 + 1 ≤ r + 1) := by omega
                  simp [z, hnot]
                · rfl
              simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel, hz_top, mul_one, hnext, add_zero]
              have hrec := hz_rec r le_rfl
              rw [hz_top, mul_one] at hrec
              have hxs : xsq r ≠ 0 := (hprev_pos r le_rfl).ne'
              have hzr : z ⟨r, by omega⟩ = -(b ⟨r, hrm⟩ / xsq r) := by
                have : xsq r * z ⟨r, by omega⟩ = -b ⟨r, hrm⟩ := by linarith
                field_simp [hxs]; linarith
              rw [hzr, hxsq_succ r hrm]
              ring
            have hdot : z ⬝ᵥ (triMatrix a b *ᵥ z) = xsq (r + 1) := by
              rw [dotProduct, Finset.sum_eq_single (⟨r + 1, hk⟩ : Fin (m + 1))]
              · rw [hz_top, hTz_top, one_mul]
              · intro j _ hjne
                by_cases hjle : j.val ≤ r
                · rw [hTz_zero j hjle, mul_zero]
                · have hjgt : ¬ (j.val ≤ r + 1) := by
                    have : j.val ≠ r + 1 := fun h ↦ hjne (Fin.ext h)
                    omega
                  simp [z, hjgt]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [← hdot]
            exact hpd z hz_ne
  let x : Fin (m + 1) → ℝ := fun i ↦ Real.sqrt (xsq i.val)
  let y : Fin m → ℝ := fun j ↦ b j / x j.castSucc
  have hx_pos : ∀ i, 0 < x i := fun i ↦ Real.sqrt_pos.mpr (hxsq_pos i.val i.isLt)
  have hy_pos : ∀ j, 0 < y j := fun j ↦ div_pos (hb j) (hx_pos j.castSucc)
  refine ⟨x, y, hx_pos, hy_pos, ?_⟩
  funext k
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext hk0
    subst hk
    rw [xyToAB_zero]
    simp only [packXY_def, Fin.val_zero, Nat.zero_mod, ↓reduceDIte, Nat.zero_div, x]
    exact Real.sq_sqrt (hxsq_pos 0 (Nat.succ_pos m)).le |>.trans hxsq_zero
  · by_cases hmod : k.val % 2 = 0
    · set j : Fin m := ⟨k.val / 2 - 1, by omega⟩
      have hkeq : k = ⟨2 * j.succ.val, by omega⟩ := Fin.ext (by simp [j]; omega)
      rw [hkeq, xyToAB_even_succ]
      have hmod' : (2 * j.succ.val) % 2 = 0 := by omega
      have hdiv' : (2 * j.succ.val) / 2 = j.succ.val := by omega
      have hmod1 : ¬ ((2 * j.val + 1) % 2 = 0) := by omega
      have hdiv1 : (2 * j.val + 1) / 2 = j.val := by omega
      simp only [packXY_def, hmod', hdiv', hmod1, hdiv1, ↓reduceDIte]
      change y j ^ 2 + x j.succ ^ 2 = a j.succ
      have hsq1 : x j.castSucc ^ 2 = xsq j.val :=
        Real.sq_sqrt (hxsq_pos j.val (by omega)).le
      have hsq2 : x j.succ ^ 2 = xsq (j.val + 1) :=
        Real.sq_sqrt (hxsq_pos (j.val + 1) j.succ.isLt).le
      simp only [y, div_pow, hsq1, hsq2, hxsq_succ j.val j.isLt]
      have hjs : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) = j.succ := Fin.ext rfl
      rw [hjs]; ring
    · set j : Fin m := ⟨k.val / 2, by omega⟩
      have hkeq : k = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
      rw [hkeq, xyToAB_odd]
      have hmod1 : ¬ ((2 * j.val + 1) % 2 = 0) := by omega
      have hdiv1 : (2 * j.val + 1) / 2 = j.val := by omega
      have hmod0 : (2 * j.val) % 2 = 0 := by omega
      have hdiv0 : (2 * j.val) / 2 = j.val := by omega
      simp only [packXY_def, hmod1, hdiv1, hmod0, hdiv0, ↓reduceDIte]
      change x j.castSucc * y j = b j
      exact mul_div_cancel₀ (b j) (hx_pos j.castSucc).ne'

private lemma lamQToMoments_mem_image {m : ℕ} {u : Fin (2 * m + 1) → ℝ}
    (hu : u ∈ lamQDomain m) :
    ∃ v ∈ posOrthant (2 * m + 1), abToMoments (xyToAB v) = lamQToMoments u := by
  rw [mem_lamQDomain] at hu
  set lam : Fin (m + 1) → ℝ := unpackLam u
  set q : Fin (m + 1) → ℝ := qFull u
  have hlam_strict : StrictMono lam := hu.2.1
  have hlam_pos : ∀ j : Fin (m + 1), 0 < lam j := fun j ↦
    lt_of_lt_of_le hu.1 (hlam_strict.monotone (Fin.zero_le j))
  have hq_pos : ∀ j : Fin (m + 1), 0 < q j := hu.2.2
  have hq_sum : ∑ j : Fin (m + 1), q j = 1 := sum_qFull u
  let f : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun r ↦ WithLp.toLp 2 (fun j ↦ lam j ^ r.val * Real.sqrt (q j))
  have hf_li : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvand : (Matrix.vandermonde lam) *ᵥ c = 0 := by
      ext j
      have hj := congr_arg (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z.ofLp j) hc
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply, f] at hj
      have hfactor : (∑ r : Fin (m + 1), lam j ^ r.val * c r) * Real.sqrt (q j) = 0 := by
        rw [Finset.sum_mul]
        convert hj using 1
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      have hsqrt_ne : Real.sqrt (q j) ≠ 0 := (Real.sqrt_pos.mpr (hq_pos j)).ne'
      have h0 := (mul_eq_zero.mp hfactor).resolve_right hsqrt_ne
      simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using h0
    have hdet_ne : (Matrix.vandermonde lam).det ≠ 0 := by
      rw [← vandermondeProd_eq_det]
      exact (vandermondeProd_pos_of_strictMono hlam_strict).ne'
    have hunit : IsUnit (Matrix.vandermonde lam) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
    exact congr_fun
      ((Matrix.mulVec_injective_of_isUnit hunit) (hvand.trans (Matrix.mulVec_zero _).symm))
  let g : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := gramSchmidt ℝ f
  let e : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := gramSchmidtNormed ℝ f
  have hg_ne : ∀ r, g r ≠ 0 := fun r ↦ gramSchmidt_ne_zero r hf_li
  have he_orth : Orthonormal ℝ e := gramSchmidtNormed_orthonormal hf_li
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun j r ↦ (e r).ofLp j
  have hUtU : Uᵀ * U = 1 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have hinner : ∑ j : Fin (m + 1), (e r).ofLp j * (e s).ofLp j = ⟪e r, e s⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    rw [hinner, orthonormal_iff_ite.mp he_orth]
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal lam
  let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Uᵀ * D * U
  let mulD : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun j ↦ lam j * z.ofLp j)
      map_add' := fun x y ↦ by ext j; simp [mul_add]
      map_smul' := fun c x ↦ by ext j; simp; ring }
  have hT_inner : ∀ r s : Fin (m + 1), T r s = ⟪e r, mulD (e s)⟫_ℝ := fun r s ↦ by
    simp only [T, D, U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mulD, LinearMap.coe_mk, AddHom.coe_mk,
      star_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hmulD_f : ∀ r : Fin m, mulD (f r.castSucc) = f r.succ := fun r ↦ by
    ext j
    simp only [mulD, f, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.val_castSucc,
      Fin.val_succ, pow_succ]
    ring
  have hT_symm : Tᵀ = T := by
    ext r s
    simp only [Matrix.transpose_apply, T, D, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hT_tridiag : ∀ r s : Fin (m + 1), s.val + 1 < r.val → T r s = 0 := by
    intro r s hlt
    rw [hT_inner r s]
    have hes_span : e s ∈ Submodule.span ℝ (f '' Set.Iic s) := by
      have hgs : g s ∈ Submodule.span ℝ (f '' Set.Iic s) := gramSchmidt_mem_span ℝ f le_rfl
      exact Submodule.smul_mem _ _ hgs
    have hmul_mem : mulD (e s) ∈ Submodule.span ℝ (f '' Set.Iio r) := by
      have hmap : mulD (e s) ∈ Submodule.map mulD (Submodule.span ℝ (f '' Set.Iic s)) :=
        Submodule.mem_map_of_mem hes_span
      rw [Submodule.map_span] at hmap
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      have hkm : k.val < m := by
        have hk' : k.val ≤ s.val := hk
        have hr' : r.val < m + 1 := r.isLt
        omega
      refine ⟨⟨k.val + 1, by omega⟩, ?_, ?_⟩
      · change k.val + 1 < r.val
        have hk' : k.val ≤ s.val := hk
        omega
      · exact (hmulD_f ⟨k.val, hkm⟩).symm
    rw [← span_gramSchmidt_Iio ℝ f r] at hmul_mem
    have hortho : ∀ w ∈ Submodule.span ℝ (gramSchmidt ℝ f '' Set.Iio r), ⟪g r, w⟫_ℝ = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨k, hk, rfl⟩
        exact gramSchmidt_orthogonal ℝ f (ne_of_gt hk)
      · exact inner_zero_right _
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    change ⟪(‖g r‖⁻¹ : ℝ) • g r, mulD (e s)⟫_ℝ = 0
    rw [inner_smul_left, RCLike.conj_to_real, hortho _ hmul_mem, mul_zero]
  let a : Fin (m + 1) → ℝ := fun i ↦ T i i
  let b : Fin m → ℝ := fun j ↦ T j.succ j.castSucc
  have hT_eq : T = triMatrix a b := by
    ext r s
    by_cases h1 : r = s
    · subst h1; simp [a, triMatrix_apply_diag]
    · by_cases h2 : s.val + 1 = r.val
      · have hsm : s.val < m := by omega
        set j : Fin m := ⟨s.val, hsm⟩
        have hr : r = j.succ := Fin.ext h2.symm
        have hs : s = j.castSucc := Fin.ext rfl
        rw [hr, hs, triMatrix_apply_subdiag]
      · by_cases h3 : r.val + 1 = s.val
        · have hrm : r.val < m := by omega
          set j : Fin m := ⟨r.val, hrm⟩
          have hr : r = j.castSucc := Fin.ext rfl
          have hs : s = j.succ := Fin.ext h3.symm
          rw [hr, hs, triMatrix_apply_superdiag]
          have := congr_fun (congr_fun hT_symm j.castSucc) j.succ
          simpa [Matrix.transpose_apply, b] using this.symm
        · have hdist : r.val + 1 < s.val ∨ s.val + 1 < r.val := by
            have : r.val ≠ s.val := fun h ↦ h1 (Fin.ext h)
            omega
          rw [triMatrix_apply_of_dist_ge_two _ _ hdist]
          rcases hdist with hlt | hlt
          · have := congr_fun (congr_fun hT_symm r) s
            rw [Matrix.transpose_apply] at this
            rw [← this, hT_tridiag s r hlt]
          · exact hT_tridiag r s hlt
  have hb_pos : ∀ j : Fin m, 0 < b j := fun j ↦ by
    change 0 < T j.succ j.castSucc
    rw [hT_inner j.succ j.castSucc]
    have hproj_mem : mulD (f j.castSucc - g j.castSucc) ∈
        Submodule.span ℝ (gramSchmidt ℝ f '' Set.Iio j.succ) := by
      have hdiff : f j.castSucc - g j.castSucc ∈ Submodule.span ℝ (f '' Set.Iio j.castSucc) := by
        dsimp only [g]
        rw [← span_gramSchmidt_Iio ℝ f j.castSucc, gramSchmidt_def ℝ f j.castSucc, sub_sub_cancel]
        refine Submodule.sum_mem _ fun k hk ↦ ?_
        rw [Submodule.starProjection_singleton]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨k, Finset.mem_Iio.mp hk, rfl⟩)
      have hmap : mulD (f j.castSucc - g j.castSucc) ∈
          Submodule.map mulD (Submodule.span ℝ (f '' Set.Iio j.castSucc)) :=
        Submodule.mem_map_of_mem hdiff
      rw [Submodule.map_span] at hmap
      rw [span_gramSchmidt_Iio]
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      have hk' : k.val < j.val := hk
      have hkm : k.val < m := lt_trans hk' j.isLt
      exact ⟨⟨k.val + 1, by omega⟩, by change k.val + 1 < j.val + 1; omega,
        (hmulD_f ⟨k.val, hkm⟩).symm⟩
    have hortho : ∀ w ∈ Submodule.span ℝ (gramSchmidt ℝ f '' Set.Iio j.succ),
        ⟪g j.succ, w⟫_ℝ = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨k, hk, rfl⟩
        exact gramSchmidt_orthogonal ℝ f (ne_of_gt hk)
      · exact inner_zero_right _
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    have hinner_g : ⟪g j.succ, mulD (g j.castSucc)⟫_ℝ = ‖g j.succ‖ ^ 2 := by
      have h1 : mulD (g j.castSucc) = f j.succ - mulD (f j.castSucc - g j.castSucc) := by
        rw [map_sub, hmulD_f j]; abel
      rw [h1, inner_sub_right, hortho _ hproj_mem, sub_zero]
      have h2 : f j.succ - g j.succ ∈ Submodule.span ℝ (gramSchmidt ℝ f '' Set.Iio j.succ) := by
        dsimp only [g]
        rw [gramSchmidt_def ℝ f j.succ, sub_sub_cancel]
        refine Submodule.sum_mem _ fun k hk ↦ ?_
        rw [Submodule.starProjection_singleton]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨k, Finset.mem_Iio.mp hk, rfl⟩)
      have hf_eq : f j.succ = g j.succ + (f j.succ - g j.succ) := by abel
      rw [hf_eq, inner_add_right, hortho _ h2, add_zero, real_inner_self_eq_norm_sq]
    change 0 < ⟪(‖g j.succ‖⁻¹ : ℝ) • g j.succ, mulD ((‖g j.castSucc‖⁻¹ : ℝ) • g j.castSucc)⟫_ℝ
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hinner_g]
    have h1 : 0 < ‖g j.succ‖ := norm_pos_iff.mpr (hg_ne j.succ)
    have h2 : 0 < ‖g j.castSucc‖ := norm_pos_iff.mpr (hg_ne j.castSucc)
    positivity
  have hpd : ∀ z : Fin (m + 1) → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (triMatrix a b *ᵥ z) := by
    intro z hz
    rw [← hT_eq]
    set y : Fin (m + 1) → ℝ := U *ᵥ z
    have hy_ne : y ≠ 0 := fun h0 ↦ hz <| by
      have := congr_arg (Uᵀ *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    have hquad : z ⬝ᵥ (T *ᵥ z) = ∑ j : Fin (m + 1), lam j * (y j) ^ 2 := by
      calc z ⬝ᵥ (T *ᵥ z)
          = z ⬝ᵥ (Uᵀ *ᵥ (D *ᵥ (U *ᵥ z))) := by
            simp only [T, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (U *ᵥ z) ⬝ᵥ (D *ᵥ (U *ᵥ z)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = ∑ j : Fin (m + 1), lam j * (y j) ^ 2 := by
            simp only [y, D, dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (m + 1), y j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hy_ne (funext hall)
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hlam_pos j).le (sq_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (hlam_pos j₀) (sq_pos_of_ne_zero hj₀)⟩
  obtain ⟨x, y, hx_pos, hy_pos, hxy⟩ := tridiag_cholesky_of_posDef hb_pos hpd
  refine ⟨packXY x y, fun k ↦ ?_, ?_⟩
  · simp only [packXY_def]; split_ifs
    · exact hx_pos _
    · exact hy_pos _
  · have hTpow : ∀ k : ℕ, T ^ k = Uᵀ * Matrix.diagonal (fun j ↦ lam j ^ k) * U := by
      intro k
      induction k with
      | zero => simp [hUtU]
      | succ k ih =>
          rw [pow_succ, ih]
          calc (Uᵀ * Matrix.diagonal (fun j ↦ lam j ^ k) * U) * (Uᵀ * D * U)
              = Uᵀ * Matrix.diagonal (fun j ↦ lam j ^ k) * (U * Uᵀ) * D * U := by
                simp only [Matrix.mul_assoc]
            _ = Uᵀ * (Matrix.diagonal (fun j ↦ lam j ^ k) * D) * U := by
                rw [hUUt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Uᵀ * Matrix.diagonal (fun j ↦ lam j ^ (k + 1)) * U := by
                rw [Matrix.diagonal_mul_diagonal]
                simp_rw [← pow_succ]
    have he0 : e 0 = f 0 := by
      have hg0 : g 0 = f 0 := gramSchmidt_bot ℝ f
      have hnorm0 : ‖f 0‖ = 1 := by
        have hsq : ‖f 0‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ j : Fin (m + 1), ‖(f 0).ofLp j‖ ^ 2
              = ∑ j : Fin (m + 1), q j := Finset.sum_congr rfl fun j _ ↦ by
                simp only [f, Fin.val_zero, pow_zero, one_mul, Real.norm_eq_abs, sq_abs,
                  Real.sq_sqrt (hq_pos j).le]
            _ = 1 := hq_sum
        nlinarith [norm_nonneg (f 0)]
      change (‖g 0‖⁻¹ : ℝ) • g 0 = f 0
      rw [hg0, hnorm0, inv_one, one_smul]
    rw [hxy]
    funext k
    simp only [abToMoments_def, lamQToMoments_def, unpackEven_packXY, unpackOdd_packXY, ← hT_eq]
    rw [hTpow (k.val + 1)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, U, Matrix.of_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, he0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, Fin.val_zero, pow_zero, one_mul]
    have hsq : Real.sqrt (q j) * Real.sqrt (q j) = q j := Real.mul_self_sqrt (hq_pos j).le
    calc Real.sqrt (q j) * lam j ^ (k.val + 1) * Real.sqrt (q j)
        = (Real.sqrt (q j) * Real.sqrt (q j)) * lam j ^ (k.val + 1) := by ring
      _ = q j * lam j ^ (k.val + 1) := by rw [hsq]

/-- Exact set equality between the images of `abToMoments ∘ xyToAB` on `posOrthant (2 * m + 1)`
and `lamQToMoments` on `lamQDomain m`. -/
theorem image_xyToMoments_eq_image_lamQToMoments (m : ℕ) :
    (abToMoments (m := m) ∘ xyToAB (m := m)) '' posOrthant (2 * m + 1) =
      lamQToMoments (m := m) '' lamQDomain m := by
  ext M
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, hu, heq, _, _, _, _⟩ := xyToMoments_spectral_data hv
    exact ⟨u, hu, heq.symm⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv, heq⟩ := lamQToMoments_mem_image hu
    exact ⟨v, hv, heq⟩

end SpectralBijection

end ProbabilityTheory

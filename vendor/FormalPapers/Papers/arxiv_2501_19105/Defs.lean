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

public import PaperLib.Analysis.Convex.CenteredLogRatio
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Shared Definitions for Weak-to-Strong Generalization Beyond the Squared Loss

Core definitions and bridge lemmas for `arXiv:2501.19105v2` (*Relating Misfit to Gain in
Weak-to-Strong Generalization Beyond the Squared Loss*, Mulgund and Pabbaraju), built on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Finite-support expectations via `PMF` (`expPMF`, `PMF.sum_toReal_eq_one`).
- Probability simplices via `Convexity.openSimplex`, `ProbabilityTheory.IsProbDist`,
  `TauCeti.fullSimplex`, and `interior (TauCeti.fullSimplex m)`, together with the
  $c$-th-coordinate chart embedding `simplexEmbed` and projection `simplexDrop`.
- Binary and multi-class entropy, KL divergence, cross-entropy, sigmoid, and logit via
  `Real.binEntropy`, `InformationTheory.finiteShannonEntropy`, `InformationTheory.binaryKLDiv`,
  `InformationTheory.discreteKLDiv`, `ProbabilityTheory.binaryPrior`, and `Real.sigmoid`.
- The $k$-convex hull $\mathrm{co}^k S$, i.i.d. empirical means, and the Jensen approximation gap
  $\mathrm{Gap}(k; \varphi|_S)$.
-/

public section

open Filter Set Topology
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2501_19105

/-! ### Finite-Support Expectations -/

section FiniteExpectation

/-- Expectation of a real-valued function under a finitely supported probability mass function
`P : PMF X`. -/
noncomputable def expPMF {X : Type*} [Fintype X] (P : PMF X) (f : X → ℝ) : ℝ :=
  ∑ x : X, (P x).toReal * f x

theorem expPMF_def {X : Type*} [Fintype X] (P : PMF X) (f : X → ℝ) :
    expPMF P f = ∑ x : X, (P x).toReal * f x := by rfl

private lemma pmf_toReal_nonneg {X : Type*} (P : PMF X) (x : X) : 0 ≤ (P x).toReal :=
  ENNReal.toReal_nonneg

private lemma pmf_toReal_pos {X : Type*} (P : PMF X) {x : X} (hx : P x ≠ 0) :
    0 < (P x).toReal :=
  ENNReal.toReal_pos hx (P.apply_ne_top x)

@[simp]
theorem expPMF_const {X : Type*} [Fintype X] (P : PMF X) (c : ℝ) :
    expPMF P (fun _ ↦ c) = c := by
  rw [expPMF_def, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

theorem expPMF_add {X : Type*} [Fintype X] (P : PMF X) (f g : X → ℝ) :
    expPMF P (fun x ↦ f x + g x) = expPMF P f + expPMF P g := by
  simp only [expPMF_def, mul_add, Finset.sum_add_distrib]

theorem expPMF_sub {X : Type*} [Fintype X] (P : PMF X) (f g : X → ℝ) :
    expPMF P (fun x ↦ f x - g x) = expPMF P f - expPMF P g := by
  simp only [expPMF_def, mul_sub, Finset.sum_sub_distrib]

theorem expPMF_mul_left {X : Type*} [Fintype X] (P : PMF X) (c : ℝ) (f : X → ℝ) :
    expPMF P (fun x ↦ c * f x) = c * expPMF P f := by
  simp only [expPMF_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

theorem expPMF_mono {X : Type*} [Fintype X] (P : PMF X) {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) : expPMF P f ≤ expPMF P g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (pmf_toReal_nonneg P x)

theorem expPMF_nonneg {X : Type*} [Fintype X] (P : PMF X) {f : X → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ expPMF P f := by
  simpa using expPMF_mono P h

theorem abs_expPMF_le {X : Type*} [Fintype X] (P : PMF X) (f : X → ℝ) :
    |expPMF P f| ≤ expPMF P (fun x ↦ |f x|) := by
  rw [expPMF_def, expPMF_def]
  calc |∑ x : X, (P x).toReal * f x|
      ≤ ∑ x : X, |(P x).toReal * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : X, (P x).toReal * |f x| := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (pmf_toReal_nonneg P x)]

theorem exists_min_pmf_weight {X : Type*} [Finite X] [Nonempty X] (P : PMF X)
    (hsupp : ∀ x : X, P x ≠ 0) :
    ∃ pmin : ℝ, 0 < pmin ∧ ∀ x : X, pmin ≤ (P x).toReal := by
  have : Fintype X := Fintype.ofFinite X
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_min_image Finset.univ (fun x : X ↦ (P x).toReal)
    Finset.univ_nonempty
  exact ⟨(P x₀).toReal, pmf_toReal_pos P (hsupp x₀), fun x ↦ hx₀ x (Finset.mem_univ x)⟩

end FiniteExpectation

/-! ### Simplex Coordinate Chart Dropping the Last Coordinate -/

section Simplices

/-- Canonical embedding $\iota : \mathbb{R}^m \to \mathbb{R}^{m+1}$ mapping
$(p_1,\dots,p_m) \mapsto (p_1,\dots,p_m, 1 - \sum_{i=1}^m p_i)$ (`appendix.tex:185`). -/
def simplexEmbed {m : ℕ} (p : EuclideanSpace ℝ (Fin m)) : Fin (m + 1) → ℝ :=
  Fin.lastCases (1 - ∑ i : Fin m, p i) (fun i ↦ p i)

theorem simplexEmbed_def {m : ℕ} (p : EuclideanSpace ℝ (Fin m)) :
    simplexEmbed p = Fin.lastCases (1 - ∑ i : Fin m, p i) (fun i ↦ p i) := by rfl

@[simp]
theorem simplexEmbed_castSucc {m : ℕ} (p : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    simplexEmbed p i.castSucc = p i := by
  simp [simplexEmbed]

@[simp]
theorem simplexEmbed_last {m : ℕ} (p : EuclideanSpace ℝ (Fin m)) :
    simplexEmbed p (Fin.last m) = 1 - ∑ i : Fin m, p i := by
  simp [simplexEmbed]

theorem sum_simplexEmbed {m : ℕ} (p : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin (m + 1), simplexEmbed p i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp

theorem simplexEmbed_mem_openSimplex {m : ℕ} {p : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ interior (TauCeti.fullSimplex m)) :
    simplexEmbed p ∈ Convexity.openSimplex (Fin (m + 1)) := by
  rw [TauCeti.mem_interior_fullSimplex_iff] at hp
  rw [Convexity.mem_openSimplex_iff]
  refine ⟨fun i ↦ ?_, sum_simplexEmbed p⟩
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [simplexEmbed_last]; linarith [hp.2]
  · rw [simplexEmbed_castSucc]; exact hp.1 j

theorem isProbDist_simplexEmbed {m : ℕ} {p : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ TauCeti.fullSimplex m) :
    ProbabilityTheory.IsProbDist (simplexEmbed p) := by
  rw [TauCeti.mem_fullSimplex_iff] at hp
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, sum_simplexEmbed p⟩
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [simplexEmbed_last]; linarith [hp.2]
  · rw [simplexEmbed_castSucc]; exact hp.1 j

/-- Projection dropping the last coordinate: $\Delta^m \to \mathring{\Delta}^m$. -/
def simplexDrop {m : ℕ} (p : Fin (m + 1) → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ p i.castSucc)

theorem simplexDrop_def {m : ℕ} (p : Fin (m + 1) → ℝ) :
    simplexDrop p = WithLp.toLp 2 (fun i : Fin m ↦ p i.castSucc) := by rfl

@[simp]
theorem simplexDrop_apply {m : ℕ} (p : Fin (m + 1) → ℝ) (i : Fin m) :
    simplexDrop p i = p i.castSucc := by rfl

@[simp]
theorem simplexDrop_simplexEmbed {m : ℕ} (p : EuclideanSpace ℝ (Fin m)) :
    simplexDrop (simplexEmbed p) = p := by
  ext i; simp

theorem simplexEmbed_simplexDrop {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hsum : ∑ i, p i = 1) : simplexEmbed (simplexDrop p) = p := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ by simp) i
  rw [simplexEmbed_last]
  have h := Fin.sum_univ_castSucc p
  simp only [simplexDrop_apply]
  linarith

theorem simplexDrop_mem_interior_fullSimplex {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp : p ∈ Convexity.openSimplex (Fin (m + 1))) :
    simplexDrop p ∈ interior (TauCeti.fullSimplex m) := by
  rw [Convexity.mem_openSimplex_iff] at hp
  rw [TauCeti.mem_interior_fullSimplex_iff]
  refine ⟨fun i ↦ hp.1 i.castSucc, ?_⟩
  have h := Fin.sum_univ_castSucc p
  simp only [simplexDrop_apply]
  linarith [hp.1 (Fin.last m), hp.2]

theorem simplexEmbed_convexComb {m : ℕ} {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin m))
    (w : Fin n → ℝ) (hw : ∑ j, w j = 1) (i : Fin (m + 1)) :
    simplexEmbed (∑ j, w j • z j) i = ∑ j, w j * simplexEmbed (z j) i := by
  have hcoord : ∀ r : Fin m, (∑ j, w j • z j) r = ∑ j, w j * (z j) r := fun r ↦ by
    change (EuclideanSpace.proj r) (∑ j, w j • z j) = _
    simp [map_sum]
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp only [simplexEmbed_last, mul_sub, mul_one, Finset.sum_sub_distrib, hw]
    congr 1
    simp_rw [hcoord]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  · simp [simplexEmbed_castSucc, hcoord]

end Simplices

/-! ### Entropy, Cross-Entropy, KL Divergence, Sigmoid, and Logit -/

section EntropyAndKL

/-- Multi-class cross-entropy $\mathrm{XE}(p \| q) = -\sum_{i=1}^c p_i \log q_i$. -/
noncomputable def multiCrossEntropy {c : ℕ} (p q : Fin c → ℝ) : ℝ :=
  -∑ i : Fin c, p i * Real.log (q i)

theorem multiCrossEntropy_def {c : ℕ} (p q : Fin c → ℝ) :
    multiCrossEntropy p q = -∑ i : Fin c, p i * Real.log (q i) := by rfl

theorem multiCrossEntropy_eq_discreteKLDiv_add_finiteShannonEntropy {c : ℕ} {p q : Fin c → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    multiCrossEntropy p q =
      InformationTheory.discreteKLDiv p q + InformationTheory.finiteShannonEntropy p := by
  rw [multiCrossEntropy_def, InformationTheory.discreteKLDiv_eq_sum,
    InformationTheory.finiteShannonEntropy_def]
  have h : ∀ i : Fin c, p i * Real.log (p i / q i) =
      p i * Real.log (p i) - p i * Real.log (q i) := fun i ↦ by
    rw [Real.log_div (hp i).ne' (hq i).ne']; ring
  simp_rw [h, Finset.sum_sub_distrib]
  ring

/-- Negative Shannon entropy on the reduced simplex $\mathbb{R}^m$:
$\psi(p) = \sum_{i=1}^{m+1} \iota(p)_i \log \iota(p)_i$. -/
noncomputable def negEntropyGen {m : ℕ} (p : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin (m + 1), simplexEmbed p i * Real.log (simplexEmbed p i)

theorem negEntropyGen_def {m : ℕ} (p : EuclideanSpace ℝ (Fin m)) :
    negEntropyGen p = ∑ i : Fin (m + 1), simplexEmbed p i * Real.log (simplexEmbed p i) := by rfl

theorem negEntropyGen_eq_neg_finiteShannonEntropy {m : ℕ} (p : EuclideanSpace ℝ (Fin m)) :
    negEntropyGen p = -InformationTheory.finiteShannonEntropy (simplexEmbed p) := by
  rw [negEntropyGen_def, InformationTheory.finiteShannonEntropy_def, neg_neg]

theorem binaryPrior_mem_openSimplex {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ProbabilityTheory.binaryPrior p ∈ Convexity.openSimplex (Fin 2) := by
  rw [Convexity.mem_openSimplex_iff]
  refine ⟨fun i ↦ ?_, ProbabilityTheory.sum_binaryPrior p⟩
  fin_cases i
  · simpa [ProbabilityTheory.binaryPrior_zero] using hp0
  · simpa [ProbabilityTheory.binaryPrior_one] using sub_pos.mpr hp1

/-- Binary cross-entropy $\mathrm{XE}(p \| q) = -p \log q - (1 - p) \log (1 - q)$. -/
noncomputable def binCrossEntropy (p q : ℝ) : ℝ :=
  -(p * Real.log q + (1 - p) * Real.log (1 - q))

theorem binCrossEntropy_def (p q : ℝ) :
    binCrossEntropy p q = -(p * Real.log q + (1 - p) * Real.log (1 - q)) := by rfl

theorem binEntropy_eq_neg_add (p : ℝ) :
    Real.binEntropy p = -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  ring

theorem binEntropy_eq_finiteShannonEntropy (p : ℝ) :
    Real.binEntropy p =
      InformationTheory.finiteShannonEntropy (ProbabilityTheory.binaryPrior p) := by
  rw [binEntropy_eq_neg_add, InformationTheory.finiteShannonEntropy_def, Fin.sum_univ_two,
    ProbabilityTheory.binaryPrior_zero, ProbabilityTheory.binaryPrior_one]

theorem binaryKLDiv_eq_discreteKLDiv (p q : ℝ) :
    InformationTheory.binaryKLDiv p q =
      InformationTheory.discreteKLDiv
        (ProbabilityTheory.binaryPrior p) (ProbabilityTheory.binaryPrior q) := by
  rw [InformationTheory.binaryKLDiv_def, InformationTheory.discreteKLDiv_eq_sum, Fin.sum_univ_two]
  simp only [ProbabilityTheory.binaryPrior_zero, ProbabilityTheory.binaryPrior_one]

theorem binCrossEntropy_eq_multiCrossEntropy (p q : ℝ) :
    binCrossEntropy p q =
      multiCrossEntropy (ProbabilityTheory.binaryPrior p) (ProbabilityTheory.binaryPrior q) := by
  rw [binCrossEntropy_def, multiCrossEntropy_def, Fin.sum_univ_two]
  simp only [ProbabilityTheory.binaryPrior_zero, ProbabilityTheory.binaryPrior_one]

theorem binCrossEntropy_eq_binaryKLDiv_add_binEntropy {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    binCrossEntropy p q = InformationTheory.binaryKLDiv p q + Real.binEntropy p := by
  rw [binCrossEntropy_eq_multiCrossEntropy, binaryKLDiv_eq_discreteKLDiv,
    binEntropy_eq_finiteShannonEntropy]
  exact multiCrossEntropy_eq_discreteKLDiv_add_finiteShannonEntropy
    (binaryPrior_mem_openSimplex hp0 hp1).1 (binaryPrior_mem_openSimplex hq0 hq1).1

/-- Logit function $\sigma^{-1}(p) = \log(p / (1 - p))$. -/
noncomputable def logit (p : ℝ) : ℝ :=
  Real.log (p / (1 - p))

theorem logit_def (p : ℝ) : logit p = Real.log (p / (1 - p)) := by rfl

private lemma one_sub_sigmoid (x : ℝ) : 1 - Real.sigmoid x = 1 / (1 + Real.exp x) := by
  rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg, one_div]

theorem sigmoid_eq_exp_div (x : ℝ) : Real.sigmoid x = Real.exp x / (1 + Real.exp x) := by
  have h := one_sub_sigmoid x
  have hden : (1 + Real.exp x : ℝ) ≠ 0 := by positivity
  have h1 : Real.sigmoid x = 1 - 1 / (1 + Real.exp x) := by linarith
  rw [h1]
  field_simp [hden]
  ring

theorem logit_sigmoid (x : ℝ) : logit (Real.sigmoid x) = x := by
  rw [logit_def, one_sub_sigmoid, sigmoid_eq_exp_div]
  have h : (0 : ℝ) < 1 + Real.exp x := by positivity
  rw [div_div_div_cancel_right₀ h.ne', div_one, Real.log_exp]

theorem sigmoid_logit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : Real.sigmoid (logit p) = p := by
  rw [sigmoid_eq_exp_div, logit_def, Real.exp_log (div_pos hp0 (by linarith))]
  have h1 : (1 - p : ℝ) ≠ 0 := by linarith
  field_simp [h1]
  ring

end EntropyAndKL

/-! ### $k$-Convex Hull and Jensen Approximation Gap -/

section KConvexHullAndGap

/-- The $k$-convex hull $\mathrm{co}^k S$ of a subset $S$ of a real vector space: all convex
combinations of $k$ elements of $S$ (`preliminaries.tex:18`, `appendix.tex:124`). -/
def kConvexHull {V : Type*} [AddCommMonoid V] [Module ℝ V] (k : ℕ) (S : Set V) : Set V :=
  {y | ∃ (x : Fin k → V) (w : Fin k → ℝ),
    (∀ i, x i ∈ S) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ y = ∑ i, w i • x i}

theorem kConvexHull_def {V : Type*} [AddCommMonoid V] [Module ℝ V] (k : ℕ) (S : Set V) :
    kConvexHull k S = {y | ∃ (x : Fin k → V) (w : Fin k → ℝ),
      (∀ i, x i ∈ S) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ y = ∑ i, w i • x i} := by rfl

@[simp]
theorem mem_kConvexHull_iff {V : Type*} [AddCommMonoid V] [Module ℝ V] {k : ℕ} {S : Set V}
    {y : V} :
    y ∈ kConvexHull k S ↔ ∃ (x : Fin k → V) (w : Fin k → ℝ),
      (∀ i, x i ∈ S) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ y = ∑ i, w i • x i := by rfl

theorem subset_kConvexHull {V : Type*} [AddCommMonoid V] [Module ℝ V] {k : ℕ} (hk : 1 ≤ k)
    (S : Set V) : S ⊆ kConvexHull k S := by
  intro y hy
  refine ⟨fun _ ↦ y, fun i ↦ if (i : ℕ) = 0 then 1 else 0, fun _ ↦ hy,
    fun i ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
  · let i₀ : Fin k := ⟨0, hk⟩
    have hsum : ∑ i : Fin k, (if (i : ℕ) = 0 then (1 : ℝ) else 0) =
        ∑ i : Fin k, if i = i₀ then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i₀, Fin.ext_iff]
    rw [hsum, Finset.sum_ite_eq' Finset.univ i₀]
    simp
  · let i₀ : Fin k := ⟨0, hk⟩
    have hsum : ∑ i : Fin k, (if (i : ℕ) = 0 then (1 : ℝ) else 0) • y =
        ∑ i : Fin k, if i = i₀ then y else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : (i : ℕ) = 0
      · have hi : i = i₀ := Fin.ext h
        simp [hi, i₀]
      · have hi : i ≠ i₀ := fun heq ↦ h (by simp [heq, i₀])
        simp [h, hi]
    rw [hsum, Finset.sum_ite_eq' Finset.univ i₀]
    simp

theorem kConvexHull_subset_convexHull {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : ℕ) (S : Set V) : kConvexHull k S ⊆ convexHull ℝ S := by
  rintro y ⟨x, w, hx, hw, hsum, rfl⟩
  exact (convex_convexHull ℝ S).sum_mem (fun i _ ↦ hw i) hsum
    (fun i _ ↦ subset_convexHull ℝ S (hx i))

theorem kConvexHull_comp {X Y Z : Type*} [AddCommMonoid Z] [Module ℝ Z]
    (k : ℕ) (F : Set (Y → Z)) (h : X → Y) :
    (fun f ↦ f ∘ h) '' kConvexHull k F = kConvexHull k ((fun f ↦ f ∘ h) '' F) := by
  ext g
  constructor
  · rintro ⟨f, ⟨fs, w, hfs, hw, hsum, rfl⟩, rfl⟩
    refine ⟨fun i ↦ fs i ∘ h, w, fun i ↦ ⟨fs i, hfs i, rfl⟩, hw, hsum, ?_⟩
    ext x; simp
  · rintro ⟨gs, w, hgs, hw, hsum, rfl⟩
    choose fs hfs hcomp using hgs
    refine ⟨∑ i, w i • fs i, ⟨fs, w, hfs, hw, hsum, rfl⟩, ?_⟩
    ext x
    simp [← hcomp]

/-- Empirical mean $\overline{Z}^{(k)}(\omega) = \frac{1}{k} \sum_{j=1}^k z_{\omega_j}$
of $k$ samples drawn from a finite-support dictionary $z : \mathrm{Fin}\,n \to V$. -/
noncomputable def iidMean {V : Type*} [AddCommMonoid V] [Module ℝ V] {n k : ℕ}
    (z : Fin n → V) (ω : Fin k → Fin n) : V :=
  ((k : ℝ)⁻¹) • ∑ j : Fin k, z (ω j)

theorem iidMean_def {V : Type*} [AddCommMonoid V] [Module ℝ V] {n k : ℕ}
    (z : Fin n → V) (ω : Fin k → Fin n) :
    iidMean z ω = ((k : ℝ)⁻¹) • ∑ j : Fin k, z (ω j) := by rfl

theorem iidMean_mem_kConvexHull {V : Type*} [AddCommMonoid V] [Module ℝ V] {n k : ℕ}
    (hk : 1 ≤ k) {S : Set V} {z : Fin n → V} (hz : ∀ i, z i ∈ S) (ω : Fin k → Fin n) :
    iidMean z ω ∈ kConvexHull k S := by
  refine ⟨fun j ↦ z (ω j), fun _ ↦ (k : ℝ)⁻¹, fun j ↦ hz (ω j), fun _ ↦ by positivity, ?_, ?_⟩
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk0]
  · rw [iidMean_def, Finset.smul_sum]

/-- Product probability weight $\prod_{j=1}^k p_{\omega_j}$ for $k$ i.i.d. draws from $p$. -/
def prodWeight {n k : ℕ} (p : Fin n → ℝ) (ω : Fin k → Fin n) : ℝ :=
  ∏ j : Fin k, p (ω j)

theorem prodWeight_def {n k : ℕ} (p : Fin n → ℝ) (ω : Fin k → Fin n) :
    prodWeight p ω = ∏ j : Fin k, p (ω j) := by rfl

theorem prodWeight_nonneg {n k : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ω : Fin k → Fin n) : 0 ≤ prodWeight p ω :=
  Finset.prod_nonneg fun j _ ↦ hp (ω j)

theorem sum_prodWeight {n k : ℕ} {p : Fin n → ℝ} (hsum : ∑ i : Fin n, p i = 1) :
    ∑ ω : Fin k → Fin n, prodWeight p ω = 1 := by
  have h := (Fintype.prod_sum (fun (_ : Fin k) (i : Fin n) ↦ p i)).symm
  simp only [prodWeight_def]
  rw [h]
  simp [hsum]

/-- The Jensen approximation gap $\mathrm{Gap}(k; \varphi|_S)$ over finitely supported random
variables $Z$ taking values in $S$ with $\mathbb{E}[Z] \in S$ (`appendix.tex:148-152`). -/
noncomputable def jensenApproxGap {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (k : ℕ) (S : Set V) (φ : V → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (z : Fin n → V) (p : Fin n → ℝ),
    (∀ i, z i ∈ S) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∑ i, p i • z i) ∈ S ∧
    r = (∑ ω : Fin k → Fin n, prodWeight p ω * φ (iidMean z ω)) - φ (∑ i, p i • z i)}

theorem jensenApproxGap_def {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (k : ℕ) (S : Set V) (φ : V → ℝ) :
    jensenApproxGap k S φ =
      sSup {r : ℝ | ∃ (n : ℕ) (z : Fin n → V) (p : Fin n → ℝ),
        (∀ i, z i ∈ S) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∑ i, p i • z i) ∈ S ∧
        r = (∑ ω : Fin k → Fin n, prodWeight p ω * φ (iidMean z ω)) - φ (∑ i, p i • z i)} := by
  rfl

theorem jensenApproxGap_set_nonempty {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {k : ℕ} (hk : 1 ≤ k) {S : Set V} (hS : S.Nonempty) (φ : V → ℝ) :
    (0 : ℝ) ∈ {r : ℝ | ∃ (n : ℕ) (z : Fin n → V) (p : Fin n → ℝ),
      (∀ i, z i ∈ S) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∑ i, p i • z i) ∈ S ∧
      r = (∑ ω : Fin k → Fin n, prodWeight p ω * φ (iidMean z ω)) - φ (∑ i, p i • z i)} := by
  obtain ⟨x₀, hx₀⟩ := hS
  refine ⟨1, fun _ ↦ x₀, fun _ ↦ 1, fun _ ↦ hx₀, fun _ ↦ by norm_num, by simp,
    by simpa using hx₀, ?_⟩
  have hmean : ∀ ω : Fin k → Fin 1, iidMean (fun _ : Fin 1 ↦ x₀) ω = x₀ := fun ω ↦ by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [iidMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hk0, one_smul]
  simp only [hmean, ← Finset.sum_mul, sum_prodWeight (p := fun _ : Fin 1 ↦ (1 : ℝ)) (by simp)]
  simp

theorem jensenApproxGap_le {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {k : ℕ} (hk : 1 ≤ k) {S : Set V} (hS : S.Nonempty) {φ : V → ℝ} {B : ℝ}
    (hB : ∀ (n : ℕ) (z : Fin n → V) (p : Fin n → ℝ),
      (∀ i, z i ∈ S) → (∀ i, 0 ≤ p i) → (∑ i, p i = 1) → (∑ i, p i • z i) ∈ S →
      (∑ ω : Fin k → Fin n, prodWeight p ω * φ (iidMean z ω)) - φ (∑ i, p i • z i) ≤ B) :
    jensenApproxGap k S φ ≤ B := by
  rw [jensenApproxGap_def]
  refine csSup_le ⟨0, jensenApproxGap_set_nonempty hk hS φ⟩ ?_
  rintro r ⟨n, z, p, hz, hp, hsum, hmean, rfl⟩
  exact hB n z p hz hp hsum hmean

theorem le_jensenApproxGap {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {k : ℕ} {S : Set V} {φ : V → ℝ}
    (hbdd : BddAbove {r : ℝ | ∃ (n : ℕ) (z : Fin n → V) (p : Fin n → ℝ),
      (∀ i, z i ∈ S) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∑ i, p i • z i) ∈ S ∧
      r = (∑ ω : Fin k → Fin n, prodWeight p ω * φ (iidMean z ω)) - φ (∑ i, p i • z i)})
    {n : ℕ} {z : Fin n → V} {p : Fin n → ℝ}
    (hz : ∀ i, z i ∈ S) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hmean : (∑ i, p i • z i) ∈ S) :
    (∑ ω : Fin k → Fin n, prodWeight p ω * φ (iidMean z ω)) - φ (∑ i, p i • z i) ≤
      jensenApproxGap k S φ :=
  le_csSup hbdd ⟨n, z, p, hz, hp, hsum, hmean, rfl⟩

end KConvexHullAndGap

end Papers.arxiv_2501_19105

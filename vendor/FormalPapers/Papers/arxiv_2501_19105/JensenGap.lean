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

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Papers.arxiv_2501_19105.Defs

import PaperLib.Probability.PopoviciuVariance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Jensen Approximation Gap and Bregman Approximation

Formalization of the Bregman approximation lemma, the Jensen approximation gap bound for negative
Shannon entropy, and its functional corollary for finite-support distributions, proved under
standard Lean axioms.

## Main Results

- `bregman_approximation_lemma`: Approximating a point in `convexHull ℝ S` by a point in
  `kConvexHull k S` in Bregman divergence up to `jensenApproxGap k (convexHull ℝ S) ψ`.
- `exists_kConvexHull_expDiscreteKLDiv_le`: Direct functional expected multi-class KL
  approximation lemma on the reduced probability simplex.
- `jensen_gap_entropy` and `jensen_gap_entropy_of_bound`: Upper bounds on the Jensen
  approximation gap of negative Shannon entropy `negEntropyGen` via concavity and Popoviciu's
  variance inequality.
- `jensen_gap_entropy_func`: Functional Jensen approximation gap bound for expected negative
  Shannon entropy `expNegEntropy P`.
-/

public section

open Filter Set Topology
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2501_19105

/-! ### Empirical Mean Expectations and Convex Hull Characterization -/

section EmpiricalMeanHelpers

private lemma sum_prodWeight_mul_single {n k : ℕ} {p : Fin n → ℝ}
    (hsum : ∑ i : Fin n, p i = 1) (f : Fin n → ℝ) (j : Fin k) :
    ∑ ω : Fin k → Fin n, prodWeight p ω * f (ω j) = ∑ i : Fin n, p i * f i := by
  let F : Fin k → Fin n → ℝ := fun r i ↦ p i * (if r = j then f i else 1)
  have hterm : ∀ ω : Fin k → Fin n,
      prodWeight p ω * f (ω j) = ∏ r : Fin k, F r (ω r) := fun ω ↦ by
    simp only [F, Finset.prod_mul_distrib, prodWeight_def, Finset.prod_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  have hcol : ∀ r : Fin k, ∑ i : Fin n, F r i = if r = j then ∑ i : Fin n, p i * f i else 1 :=
    fun r ↦ by
      by_cases hr : r = j
      · simp [F, hr]
      · simp [F, hr, hsum]
  simp_rw [hcol]
  simp

private lemma sum_prodWeight_mul_pair {n k : ℕ} {p : Fin n → ℝ}
    (hsum : ∑ i : Fin n, p i = 1) (g h : Fin n → ℝ) {j l : Fin k} (hjl : j ≠ l) :
    ∑ ω : Fin k → Fin n, prodWeight p ω * (g (ω j) * h (ω l)) =
      (∑ i : Fin n, p i * g i) * (∑ i : Fin n, p i * h i) := by
  let F : Fin k → Fin n → ℝ :=
    fun r i ↦ p i * ((if r = j then g i else 1) * (if r = l then h i else 1))
  have hterm : ∀ ω : Fin k → Fin n,
      prodWeight p ω * (g (ω j) * h (ω l)) = ∏ r : Fin k, F r (ω r) := fun ω ↦ by
    simp only [F, Finset.prod_mul_distrib, prodWeight_def, Finset.prod_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  have hcol : ∀ r : Fin k, ∑ i : Fin n, F r i =
      (if r = j then ∑ i : Fin n, p i * g i else 1) *
        (if r = l then ∑ i : Fin n, p i * h i else 1) := fun r ↦ by
    by_cases hrj : r = j
    · subst hrj
      simp [F, hjl]
    · by_cases hrl : r = l
      · subst hrl
        simp [F, hjl.symm]
      · simp [F, hrj, hrl, hsum]
  simp_rw [hcol, Finset.prod_mul_distrib]
  simp

private lemma sum_prodWeight_smul_single {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {n k : ℕ} {p : Fin n → ℝ} (hsum : ∑ i : Fin n, p i = 1) (z : Fin n → V) (j : Fin k) :
    ∑ ω : Fin k → Fin n, prodWeight p ω • z (ω j) = ∑ i : Fin n, p i • z i := by
  have hsplit : ∀ ω : Fin k → Fin n,
      prodWeight p ω • z (ω j) =
        ∑ i : Fin n, (prodWeight p ω * (if ω j = i then (1 : ℝ) else 0)) • z i := fun ω ↦ by
    have h1 : ∀ i : Fin n,
        (prodWeight p ω * (if ω j = i then (1 : ℝ) else 0)) • z i =
          if ω j = i then prodWeight p ω • z i else 0 := fun i ↦ by
      split_ifs <;> simp
    simp_rw [h1]
    simp
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  have hmarg := sum_prodWeight_mul_single hsum (fun r : Fin n ↦ if r = i then (1 : ℝ) else 0) j
  rw [hmarg]
  have h2 : ∑ r : Fin n, p r * (if r = i then (1 : ℝ) else 0) = p i := by
    have h3 : ∀ r : Fin n, p r * (if r = i then (1 : ℝ) else 0) = if r = i then p r else 0 :=
      fun r ↦ by split_ifs <;> simp
    simp_rw [h3]
    simp
  rw [h2]

/-- The expectation of the i.i.d. empirical mean equals the single-draw expectation. -/
theorem sum_prodWeight_smul_iidMean {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {n k : ℕ} (hk : 1 ≤ k) (z : Fin n → V) {p : Fin n → ℝ} (hsum : ∑ i : Fin n, p i = 1) :
    ∑ ω : Fin k → Fin n, prodWeight p ω • iidMean z ω = ∑ i : Fin n, p i • z i := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∀ ω : Fin k → Fin n,
      prodWeight p ω • iidMean z ω =
        ((k : ℝ)⁻¹) • ∑ j : Fin k, prodWeight p ω • z (ω j) := fun ω ↦ by
    rw [iidMean_def, smul_comm, Finset.smul_sum]
  simp_rw [h1]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [sum_prodWeight_smul_single hsum z]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hk0, one_smul]

/-- Scalar expectation of a linear functional applied to an i.i.d. empirical mean. -/
theorem sum_prodWeight_mul_linearMap_iidMean {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {n k : ℕ} (hk : 1 ≤ k) (z : Fin n → V) {p : Fin n → ℝ} (hsum : ∑ i : Fin n, p i = 1)
    (L : V →ₗ[ℝ] ℝ) :
    ∑ ω : Fin k → Fin n, prodWeight p ω * L (iidMean z ω) = L (∑ i : Fin n, p i • z i) := by
  have h := congrArg L (sum_prodWeight_smul_iidMean hk z hsum)
  simpa [map_sum, map_smul, smul_eq_mul] using h

/-- Averaging principle for finite convex combinations: if a weighted average is at most `B`,
some point achieves value at most `B`. -/
private theorem exists_le_of_convex_sum_le {ι : Type*} [Fintype ι] {w f : ι → ℝ} {B : ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hle : ∑ i, w i * f i ≤ B) :
    ∃ i, f i ≤ B := by
  by_contra h
  push Not at h
  have hpos : ∃ i₀ : ι, 0 < w i₀ := by
    by_contra h0
    push Not at h0
    have hzero : ∀ i : ι, w i = 0 := fun i ↦ le_antisymm (h0 i) (hw_nn i)
    have : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
    linarith
  obtain ⟨i₀, hi₀⟩ := hpos
  have hlt : ∑ i : ι, w i * B < ∑ i : ι, w i * f i := by
    refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (le_of_lt (h i)) (hw_nn i)) ?_
    exact ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (h i₀) hi₀⟩
  rw [← Finset.sum_mul, hw_sum, one_mul] at hlt
  linarith

/-- Characterization of membership in `convexHull ℝ S` via finite `Fin n`-indexed convex
combinations. -/
theorem mem_convexHull_iff_exists_fin {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Set V} {y : V} :
    y ∈ convexHull ℝ S ↔
      ∃ (n : ℕ) (z : Fin n → V) (p : Fin n → ℝ),
        (∀ i, z i ∈ S) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ y = ∑ i, p i • z i := by
  constructor
  · intro hy
    rw [convexHull_eq S] at hy
    rcases hy with ⟨ι, t, w, z, hw, hsum, hz, rfl⟩
    let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
    refine ⟨t.card, fun i ↦ z (e i).1, fun i ↦ w (e i).1, fun i ↦ hz (e i).1 (e i).2,
      fun i ↦ hw (e i).1 (e i).2, ?_, ?_⟩
    · rw [Fintype.sum_equiv e _ (fun x : t ↦ w x.1) (fun _ ↦ rfl), Finset.sum_coe_sort t w, hsum]
    · rw [Finset.centerMass, hsum, inv_one, one_smul, ← Finset.sum_coe_sort t (fun x ↦ w x • z x)]
      exact (Fintype.sum_equiv e _ (fun x : t ↦ w x.1 • z x.1) (fun _ ↦ rfl)).symm
  · rintro ⟨n, z, p, hz, hp, hsum, rfl⟩
    exact (convex_convexHull ℝ S).sum_mem (fun i _ ↦ hp i) hsum
      (fun i _ ↦ subset_convexHull ℝ S (hz i))

end EmpiricalMeanHelpers

/-! ### Expected Negative Shannon Entropy and Bregman Approximation -/

section BregmanApproximation

/-- Expected negative Shannon entropy $\Psi[f] = \mathbb{E}_{X \sim P}[\psi(f(X))]$ over a finite
domain `X`. -/
noncomputable def expNegEntropy {X : Type*} [Fintype X] {m : ℕ} (P : PMF X)
    (f : X → EuclideanSpace ℝ (Fin m)) : ℝ :=
  expPMF P (fun x ↦ negEntropyGen (f x))

theorem expNegEntropy_def {X : Type*} [Fintype X] {m : ℕ} (P : PMF X)
    (f : X → EuclideanSpace ℝ (Fin m)) :
    expNegEntropy P f = expPMF P (fun x ↦ negEntropyGen (f x)) := by rfl

theorem expNegEntropy_eq {X : Type*} [Fintype X] (m : ℕ) (P : PMF X) :
    expNegEntropy (m := m) P = fun f ↦ expPMF P (fun x ↦ negEntropyGen (f x)) := by rfl

/-- Bregman approximation lemma with an explicit upper bound `B` on the `k`-sample Jensen
approximation gap over `convexHull ℝ S`. -/
theorem bregman_approximation_of_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ψ : V → ℝ} {S : Set V} {w y : V} {k : ℕ} (hk : 1 ≤ k) (hy : y ∈ convexHull ℝ S) {B : ℝ}
    (hB : ∀ (n : ℕ) (z : Fin n → V) (p : Fin n → ℝ),
      (∀ i, z i ∈ convexHull ℝ S) → (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      (∑ ω : Fin k → Fin n, prodWeight p ω * ψ (iidMean z ω)) - ψ (∑ i, p i • z i) ≤ B) :
    ∃ x ∈ kConvexHull k S, bregmanDivergence ψ x w ≤ bregmanDivergence ψ y w + B := by
  obtain ⟨n, z, p, hz, hp, hsum, rfl⟩ := mem_convexHull_iff_exists_fin.mp hy
  let L : V →ₗ[ℝ] ℝ := (fderiv ℝ ψ w).toLinearMap
  have hpoint : ∀ ω : Fin k → Fin n,
      bregmanDivergence ψ (iidMean z ω) w - bregmanDivergence ψ (∑ i, p i • z i) w =
        (ψ (iidMean z ω) - ψ (∑ i, p i • z i)) -
          (L (iidMean z ω) - L (∑ i, p i • z i)) := fun ω ↦ by
    rw [bregmanDivergence_def, bregmanDivergence_def]
    have h1 : fderiv ℝ ψ w (iidMean z ω - w) = L (iidMean z ω) - L w := by
      change L (iidMean z ω - w) = _
      exact map_sub L _ _
    have h2 : fderiv ℝ ψ w ((∑ i, p i • z i) - w) = L (∑ i, p i • z i) - L w := by
      change L ((∑ i, p i • z i) - w) = _
      exact map_sub L _ _
    rw [h1, h2]
    ring
  have hexp :
      ∑ ω : Fin k → Fin n, prodWeight p ω *
          (bregmanDivergence ψ (iidMean z ω) w - bregmanDivergence ψ (∑ i, p i • z i) w) =
        (∑ ω : Fin k → Fin n, prodWeight p ω * ψ (iidMean z ω)) - ψ (∑ i, p i • z i) := by
    simp_rw [hpoint, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_prodWeight hsum,
      one_mul, sum_prodWeight_mul_linearMap_iidMean hk z hsum L]
    ring
  have hle : ∑ ω : Fin k → Fin n, prodWeight p ω *
      (bregmanDivergence ψ (iidMean z ω) w - bregmanDivergence ψ (∑ i, p i • z i) w) ≤ B := by
    rw [hexp]
    exact hB n z p (fun i ↦ subset_convexHull ℝ S (hz i)) hp hsum
  obtain ⟨ω, hω⟩ := exists_le_of_convex_sum_le (prodWeight_nonneg hp) (sum_prodWeight hsum) hle
  exact ⟨iidMean z ω, iidMean_mem_kConvexHull hk hz ω, by linarith⟩

/-- Bregman approximation lemma: any point `y ∈ convexHull ℝ S` can be approximated by a point
`x ∈ kConvexHull k S` in Bregman divergence up to the Jensen approximation gap
`jensenApproxGap k (convexHull ℝ S) ψ`. -/
theorem bregman_approximation_lemma {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ψ : V → ℝ} {S : Set V} {w y : V} {k : ℕ} (hk : 1 ≤ k) (hy : y ∈ convexHull ℝ S)
    (hbdd : BddAbove {r : ℝ | ∃ (n : ℕ) (z : Fin n → V) (p : Fin n → ℝ),
      (∀ i, z i ∈ convexHull ℝ S) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∑ i, p i • z i) ∈ convexHull ℝ S ∧
      r = (∑ ω : Fin k → Fin n, prodWeight p ω * ψ (iidMean z ω)) - ψ (∑ i, p i • z i)}) :
    ∃ x ∈ kConvexHull k S,
      bregmanDivergence ψ x w ≤
        bregmanDivergence ψ y w + jensenApproxGap k (convexHull ℝ S) ψ := by
  refine bregman_approximation_of_bound hk hy fun n z p hz hp hsum ↦ ?_
  have hmean : (∑ i, p i • z i) ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).sum_mem (fun i _ ↦ hp i) hsum (fun i _ ↦ hz i)
  exact le_jensenApproxGap hbdd hz hp hsum hmean

private lemma discreteKLDiv_simplexEmbed_eq_negEntropyGen_sub {m : ℕ}
    {p q : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ interior (TauCeti.fullSimplex m))
    (hq : q ∈ interior (TauCeti.fullSimplex m)) :
    InformationTheory.discreteKLDiv (simplexEmbed p) (simplexEmbed q) =
      negEntropyGen p - ∑ i : Fin (m + 1), simplexEmbed p i * Real.log (simplexEmbed q i) := by
  rw [InformationTheory.discreteKLDiv_eq_sum, negEntropyGen_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp_pos : 0 < simplexEmbed p i :=
    (Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex hp)).1 i
  have hq_pos : 0 < simplexEmbed q i :=
    (Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex hq)).1 i
  rw [Real.log_div hp_pos.ne' hq_pos.ne']
  ring

private lemma convex_pi_interior_fullSimplex {X : Type*} (m : ℕ) :
    Convex ℝ {f : X → EuclideanSpace ℝ (Fin m) | ∀ x, f x ∈ interior (TauCeti.fullSimplex m)} := by
  intro f hf g hg a b ha hb hab x
  exact (TauCeti.convex_fullSimplex m).interior (hf x) (hg x) ha hb hab

private lemma sum_prodWeight_mul_simplexEmbed_iidMean {m n k : ℕ} (hk : 1 ≤ k)
    (z : Fin n → EuclideanSpace ℝ (Fin m)) {p : Fin n → ℝ} (hsum : ∑ i : Fin n, p i = 1)
    (i : Fin (m + 1)) :
    ∑ ω : Fin k → Fin n, prodWeight p ω * simplexEmbed (iidMean z ω) i =
      simplexEmbed (∑ r : Fin n, p r • z r) i := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv_sum : ∑ _j : Fin k, (k : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk0]
  have hemb : ∀ ω : Fin k → Fin n,
      simplexEmbed (iidMean z ω) i =
        (k : ℝ)⁻¹ * ∑ j : Fin k, simplexEmbed (z (ω j)) i := fun ω ↦ by
    have h1 : iidMean z ω = ∑ j : Fin k, ((k : ℝ)⁻¹) • z (ω j) := by
      rw [iidMean_def, Finset.smul_sum]
    rw [h1, simplexEmbed_convexComb (fun j ↦ z (ω j)) (fun _ ↦ (k : ℝ)⁻¹) hinv_sum i,
      ← Finset.mul_sum]
  simp_rw [hemb]
  have hswap :
      ∑ ω : Fin k → Fin n, prodWeight p ω * ((k : ℝ)⁻¹ * ∑ j : Fin k, simplexEmbed (z (ω j)) i) =
        (k : ℝ)⁻¹ * ∑ j : Fin k, ∑ ω : Fin k → Fin n,
          prodWeight p ω * simplexEmbed (z (ω j)) i := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
    ring
  rw [hswap]
  simp_rw [sum_prodWeight_mul_single hsum (fun r ↦ simplexEmbed (z r) i)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hk0, one_mul, simplexEmbed_convexComb z p hsum i]

/-- Direct functional expected multi-class KL approximation lemma with an explicit gap bound `B`.
-/
theorem exists_kConvexHull_expDiscreteKLDiv_le_of_bound {X : Type*} [Fintype X] {m : ℕ} (P : PMF X)
    {F : Set (X → EuclideanSpace ℝ (Fin m))}
    (hF : ∀ f ∈ F, ∀ x, f x ∈ interior (TauCeti.fullSimplex m))
    {w y : X → EuclideanSpace ℝ (Fin m)} (hw : ∀ x, w x ∈ interior (TauCeti.fullSimplex m))
    (hy : y ∈ convexHull ℝ F) {k : ℕ} (hk : 1 ≤ k) {B : ℝ}
    (hB : ∀ (n : ℕ) (z : Fin n → X → EuclideanSpace ℝ (Fin m)) (p : Fin n → ℝ),
      (∀ i, z i ∈ convexHull ℝ F) → (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      (∑ ω : Fin k → Fin n, prodWeight p ω * expNegEntropy P (iidMean z ω)) -
        expNegEntropy P (∑ i, p i • z i) ≤ B) :
    ∃ g ∈ kConvexHull k F,
      expPMF P (fun x ↦
          InformationTheory.discreteKLDiv (simplexEmbed (g x)) (simplexEmbed (w x))) ≤
        expPMF P (fun x ↦
            InformationTheory.discreteKLDiv (simplexEmbed (y x)) (simplexEmbed (w x))) + B := by
  obtain ⟨n, z, p, hz, hp, hsum, rfl⟩ := mem_convexHull_iff_exists_fin.mp hy
  have hconv_sub : convexHull ℝ F ⊆ {f | ∀ x, f x ∈ interior (TauCeti.fullSimplex m)} :=
    convexHull_min hF (convex_pi_interior_fullSimplex m)
  have hy_mem : ∀ x, (∑ i, p i • z i) x ∈ interior (TauCeti.fullSimplex m) :=
    hconv_sub ((convex_convexHull ℝ F).sum_mem (fun i _ ↦ hp i) hsum
      (fun i _ ↦ subset_convexHull ℝ F (hz i)))
  have hmean_mem : ∀ ω : Fin k → Fin n,
      ∀ x, (iidMean z ω) x ∈ interior (TauCeti.fullSimplex m) := fun ω ↦
    hconv_sub (kConvexHull_subset_convexHull k F (iidMean_mem_kConvexHull hk hz ω))
  have hid_x : ∀ x : X,
      (∑ ω : Fin k → Fin n,
          prodWeight p ω * InformationTheory.discreteKLDiv
            (simplexEmbed (iidMean z ω x)) (simplexEmbed (w x))) -
        InformationTheory.discreteKLDiv
          (simplexEmbed ((∑ i, p i • z i) x)) (simplexEmbed (w x)) =
      (∑ ω : Fin k → Fin n, prodWeight p ω * negEntropyGen (iidMean z ω x)) -
        negEntropyGen ((∑ i, p i • z i) x) := fun x ↦ by
    have hterm : ∀ ω : Fin k → Fin n,
        InformationTheory.discreteKLDiv
            (simplexEmbed (iidMean z ω x)) (simplexEmbed (w x)) =
          negEntropyGen (iidMean z ω x) -
            ∑ i : Fin (m + 1),
              simplexEmbed (iidMean z ω x) i * Real.log (simplexEmbed (w x) i) := fun ω ↦
      discreteKLDiv_simplexEmbed_eq_negEntropyGen_sub (hmean_mem ω x) (hw x)
    simp_rw [hterm, mul_sub, Finset.sum_sub_distrib,
      discreteKLDiv_simplexEmbed_eq_negEntropyGen_sub (hy_mem x) (hw x)]
    have hlin :
        ∑ ω : Fin k → Fin n, prodWeight p ω *
            ∑ i : Fin (m + 1),
              simplexEmbed (iidMean z ω x) i * Real.log (simplexEmbed (w x) i) =
          ∑ i : Fin (m + 1),
            simplexEmbed ((∑ r, p r • z r) x) i * Real.log (simplexEmbed (w x) i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmul : ∀ ω : Fin k → Fin n,
          prodWeight p ω *
              (simplexEmbed (iidMean z ω x) i * Real.log (simplexEmbed (w x) i)) =
            (prodWeight p ω * simplexEmbed (iidMean (fun r ↦ z r x) ω) i) *
              Real.log (simplexEmbed (w x) i) := fun ω ↦ by
        have hx : iidMean z ω x = iidMean (fun r ↦ z r x) ω := by
          simp [iidMean_def]
        rw [hx]
        ring
      simp_rw [hmul, ← Finset.sum_mul]
      rw [sum_prodWeight_mul_simplexEmbed_iidMean hk (fun r ↦ z r x) hsum i]
      have hyx : (∑ r : Fin n, p r • z r) x = ∑ r : Fin n, p r • z r x := by
        simp
      rw [hyx]
    rw [hlin]
    ring
  have hexp :
      ∑ ω : Fin k → Fin n, prodWeight p ω *
          (expPMF P (fun x ↦ InformationTheory.discreteKLDiv
              (simplexEmbed (iidMean z ω x)) (simplexEmbed (w x))) -
            expPMF P (fun x ↦ InformationTheory.discreteKLDiv
              (simplexEmbed ((∑ i, p i • z i) x)) (simplexEmbed (w x)))) =
        (∑ ω : Fin k → Fin n, prodWeight p ω * expNegEntropy P (iidMean z ω)) -
          expNegEntropy P (∑ i, p i • z i) := by
    have hlhs :
        ∑ ω : Fin k → Fin n, prodWeight p ω *
            (expPMF P (fun x ↦ InformationTheory.discreteKLDiv
                (simplexEmbed (iidMean z ω x)) (simplexEmbed (w x))) -
              expPMF P (fun x ↦ InformationTheory.discreteKLDiv
                (simplexEmbed ((∑ i, p i • z i) x)) (simplexEmbed (w x)))) =
          expPMF P (fun x ↦
            (∑ ω : Fin k → Fin n,
              prodWeight p ω * InformationTheory.discreteKLDiv
                (simplexEmbed (iidMean z ω x)) (simplexEmbed (w x))) -
            InformationTheory.discreteKLDiv
              (simplexEmbed ((∑ i, p i • z i) x)) (simplexEmbed (w x))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_prodWeight hsum, one_mul,
        expPMF_sub]
      congr 1
      simp_rw [expPMF_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
      ring
    have hrhs :
        (∑ ω : Fin k → Fin n, prodWeight p ω * expNegEntropy P (iidMean z ω)) -
          expNegEntropy P (∑ i, p i • z i) =
          expPMF P (fun x ↦
            (∑ ω : Fin k → Fin n, prodWeight p ω * negEntropyGen (iidMean z ω x)) -
            negEntropyGen ((∑ i, p i • z i) x)) := by
      rw [expPMF_sub, expNegEntropy_def]
      congr 1
      simp_rw [expNegEntropy_def, expPMF_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
      ring
    rw [hlhs, hrhs]
    congr 1
    funext x
    exact hid_x x
  have hle :
      ∑ ω : Fin k → Fin n, prodWeight p ω *
        (expPMF P (fun x ↦ InformationTheory.discreteKLDiv
            (simplexEmbed (iidMean z ω x)) (simplexEmbed (w x))) -
          expPMF P (fun x ↦ InformationTheory.discreteKLDiv
            (simplexEmbed ((∑ i, p i • z i) x)) (simplexEmbed (w x)))) ≤
        B := by
    rw [hexp]
    exact hB n z p (fun i ↦ subset_convexHull ℝ F (hz i)) hp hsum
  obtain ⟨ω, hω⟩ := exists_le_of_convex_sum_le (prodWeight_nonneg hp) (sum_prodWeight hsum) hle
  exact ⟨iidMean z ω, iidMean_mem_kConvexHull hk hz ω, by linarith⟩

/-- Functional expected multi-class KL approximation lemma via `jensenApproxGap`. -/
theorem exists_kConvexHull_expDiscreteKLDiv_le {X : Type*} [Fintype X] {m : ℕ} (P : PMF X)
    {F : Set (X → EuclideanSpace ℝ (Fin m))}
    (hF : ∀ f ∈ F, ∀ x, f x ∈ interior (TauCeti.fullSimplex m))
    {w y : X → EuclideanSpace ℝ (Fin m)} (hw : ∀ x, w x ∈ interior (TauCeti.fullSimplex m))
    (hy : y ∈ convexHull ℝ F) {k : ℕ} (hk : 1 ≤ k)
    (hbdd : BddAbove {r : ℝ | ∃ (n : ℕ) (z : Fin n → X → EuclideanSpace ℝ (Fin m)) (p : Fin n → ℝ),
      (∀ i, z i ∈ convexHull ℝ F) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∑ i, p i • z i) ∈ convexHull ℝ F ∧
      r = (∑ ω : Fin k → Fin n, prodWeight p ω * expNegEntropy P (iidMean z ω)) -
        expNegEntropy P (∑ i, p i • z i)}) :
    ∃ g ∈ kConvexHull k F,
      expPMF P (fun x ↦
          InformationTheory.discreteKLDiv (simplexEmbed (g x)) (simplexEmbed (w x))) ≤
        expPMF P (fun x ↦
            InformationTheory.discreteKLDiv (simplexEmbed (y x)) (simplexEmbed (w x))) +
          jensenApproxGap k (convexHull ℝ F) (expNegEntropy P) := by
  refine exists_kConvexHull_expDiscreteKLDiv_le_of_bound P hF hw hy hk fun n z p hz hp hsum ↦ ?_
  have hmean : (∑ i, p i • z i) ∈ convexHull ℝ F :=
    (convex_convexHull ℝ F).sum_mem (fun i _ ↦ hp i) hsum (fun i _ ↦ hz i)
  exact le_jensenApproxGap hbdd hz hp hsum hmean

end BregmanApproximation

/-! ### Jensen Approximation Gap of Negative Shannon Entropy -/

section JensenGapEntropy

/-- For `a > 0`, the function `t ↦ t * log t - (a / 2) * t ^ 2` is concave on `[1 / a, ∞)`. -/
theorem concaveOn_mul_log_sub_half_mul_sq {a : ℝ} (ha : 0 < a) :
    ConcaveOn ℝ (Set.Ici (1 / a)) (fun t : ℝ ↦ t * Real.log t - (a / 2) * t ^ 2) := by
  let φ : ℝ → ℝ := fun t ↦ t * Real.log t - (a / 2) * t ^ 2
  have hderiv1 : ∀ t : ℝ, 0 < t → HasDerivAt φ (Real.log t + 1 - a * t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log t + 1) t :=
      Real.hasDerivAt_mul_log ht.ne'
    have h2 : HasDerivAt (fun x : ℝ ↦ (a / 2) * x ^ 2) (a * t) t := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      refine (hsq.const_mul (a / 2)).congr_deriv ?_
      ring
    exact h1.sub h2
  have hderiv_eq : ∀ t : ℝ, 0 < t → deriv φ t = Real.log t + 1 - a * t := fun t ht ↦
    (hderiv1 t ht).deriv
  have hderiv2 : ∀ t : ℝ, 0 < t → HasDerivAt (deriv φ) (t⁻¹ - a) t := fun t ht ↦ by
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log x + 1 - a * x) (t⁻¹ - a) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.log x + 1) t⁻¹ t := by
        simpa using (Real.hasDerivAt_log ht.ne').add_const (1 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ ↦ a * x) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      exact h1.sub h2
    refine hlog.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact hderiv_eq x hx
  have hpos_Ici : ∀ t ∈ Set.Ici (1 / a), 0 < t := fun t ht ↦
    lt_of_lt_of_le (one_div_pos.mpr ha) ht
  refine concaveOn_of_deriv2_nonpos' (convex_Ici (1 / a))
    (fun t ht ↦ (hderiv1 t (hpos_Ici t ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv2 t (hpos_Ici t ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_)
  change deriv (deriv φ) t ≤ 0
  rw [(hderiv2 t (hpos_Ici t ht)).deriv]
  have hinv : t⁻¹ ≤ a := by
    have ht1 : 1 / a ≤ t := ht
    have hle := inv_anti₀ (one_div_pos.mpr ha) ht1
    simpa [one_div] using hle
  linarith

/-- Second moment minus squared mean of an i.i.d. empirical mean equals `1 / k` times the
single-draw variance. -/
theorem iidMean_second_moment_sub_sq {n k : ℕ} (hk : 1 ≤ k) (z : Fin n → ℝ)
    {p : Fin n → ℝ} (hsum : ∑ i : Fin n, p i = 1) :
    (∑ ω : Fin k → Fin n, prodWeight p ω * ((k : ℝ)⁻¹ * ∑ j : Fin k, z (ω j)) ^ 2) -
        (∑ i : Fin n, p i * z i) ^ 2 =
      (1 / (k : ℝ)) * ∑ i : Fin n, p i * (z i - ∑ r : Fin n, p r * z r) ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let μ : ℝ := ∑ i : Fin n, p i * z i
  let v : ℝ := ∑ i : Fin n, p i * (z i) ^ 2
  have hvar : ∑ i : Fin n, p i * (z i - μ) ^ 2 = v - μ ^ 2 := by
    have hexp : ∀ i : Fin n, p i * (z i - μ) ^ 2 =
        p i * (z i) ^ 2 - 2 * μ * (p i * z i) + p i * μ ^ 2 := fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hsum, one_mul]
    dsimp only [μ, v]
    ring
  have hsq : ∀ ω : Fin k → Fin n,
      prodWeight p ω * ((k : ℝ)⁻¹ * ∑ j : Fin k, z (ω j)) ^ 2 =
        ((k : ℝ) ^ 2)⁻¹ * ∑ j : Fin k, ∑ l : Fin k,
          prodWeight p ω * (z (ω j) * z (ω l)) := fun ω ↦ by
    rw [mul_pow, sq (∑ j : Fin k, z (ω j)), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inv_pow]
    ring
  simp_rw [hsq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hswap :
      ∑ j : Fin k, ∑ ω : Fin k → Fin n, ∑ l : Fin k, prodWeight p ω * (z (ω j) * z (ω l)) =
        ∑ j : Fin k, ∑ l : Fin k, ∑ ω : Fin k → Fin n, prodWeight p ω * (z (ω j) * z (ω l)) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [hswap]
  have hpair : ∀ j l : Fin k,
      ∑ ω : Fin k → Fin n, prodWeight p ω * (z (ω j) * z (ω l)) =
        if j = l then v else μ ^ 2 := fun j l ↦ by
    by_cases hjl : j = l
    · subst hjl
      simp only [↓reduceIte, ← sq]
      exact sum_prodWeight_mul_single hsum (fun i ↦ (z i) ^ 2) j
    · simp only [hjl, ↓reduceIte]
      rw [sum_prodWeight_mul_pair hsum z z hjl, sq]
  simp_rw [hpair]
  have hinner : ∀ j : Fin k, ∑ l : Fin k, (if j = l then v else μ ^ 2) =
      v + ((k : ℝ) - 1) * μ ^ 2 := fun j ↦ by
    have hsplit : ∀ l : Fin k,
        (if j = l then v else μ ^ 2) = μ ^ 2 + (if j = l then v - μ ^ 2 else 0) := fun l ↦ by
      split_ifs <;> ring
    simp [hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hvar]
  change ((k : ℝ) ^ 2)⁻¹ * ((k : ℝ) * (v + ((k : ℝ) - 1) * μ ^ 2)) - μ ^ 2 =
    1 / (k : ℝ) * (v - μ ^ 2)
  field_simp [hk0]
  ring

private lemma inv_le_simplexEmbed_of_mem_convexHull {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS : S ⊆ interior (TauCeti.fullSimplex m)) {a : Fin (m + 1) → ℝ}
    (ha_bound : ∀ p ∈ S, ∀ i, (simplexEmbed p i)⁻¹ ≤ a i)
    {q : EuclideanSpace ℝ (Fin m)} (hq : q ∈ convexHull ℝ S) (i : Fin (m + 1)) :
    (a i)⁻¹ ≤ simplexEmbed q i := by
  obtain ⟨n, z, p, hz, hp, hsum, rfl⟩ := mem_convexHull_iff_exists_fin.mp hq
  rw [simplexEmbed_convexComb z p hsum i]
  have hle : ∑ r : Fin n, p r * (a i)⁻¹ ≤ ∑ r : Fin n, p r * simplexEmbed (z r) i := by
    refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (hp r)
    have hpos : 0 < simplexEmbed (z r) i :=
      (Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex (hS (hz r)))).1 i
    have hinv := inv_anti₀ (inv_pos.mpr hpos) (ha_bound (z r) (hz r) i)
    simpa using hinv
  rw [← Finset.sum_mul, hsum, one_mul] at hle
  exact hle

private lemma simplexEmbed_mem_Icc_of_bound {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS : S ⊆ interior (TauCeti.fullSimplex m)) {a : Fin (m + 1) → ℝ}
    (ha_bound : ∀ p ∈ S, ∀ i, (simplexEmbed p i)⁻¹ ≤ a i)
    {q : EuclideanSpace ℝ (Fin m)} (hq : q ∈ convexHull ℝ S) (i : Fin (m + 1)) :
    simplexEmbed q i ∈
      Set.Icc ((a i)⁻¹) (1 - ∑ j ∈ Finset.univ.erase i, (a j)⁻¹) := by
  refine ⟨inv_le_simplexEmbed_of_mem_convexHull hS ha_bound hq i, ?_⟩
  have hsum1 : simplexEmbed q i + ∑ j ∈ Finset.univ.erase i, simplexEmbed q j = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun j ↦ simplexEmbed q j) (Finset.mem_univ i),
      sum_simplexEmbed]
  have herase : ∑ j ∈ Finset.univ.erase i, (a j)⁻¹ ≤
      ∑ j ∈ Finset.univ.erase i, simplexEmbed q j :=
    Finset.sum_le_sum fun j _ ↦ inv_le_simplexEmbed_of_mem_convexHull hS ha_bound hq j
  linarith

private lemma negEntropyGen_gap_pointwise_le {m n k : ℕ} (hk : 1 ≤ k)
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : S ⊆ interior (TauCeti.fullSimplex m))
    {a : Fin (m + 1) → ℝ} (ha_pos : ∀ i, 0 < a i)
    (ha_bound : ∀ q ∈ S, ∀ i, (simplexEmbed q i)⁻¹ ≤ a i)
    {z : Fin n → EuclideanSpace ℝ (Fin m)} {p : Fin n → ℝ}
    (hz : ∀ r, z r ∈ convexHull ℝ S) (hp : ∀ r, 0 ≤ p r) (hsum : ∑ r, p r = 1) :
    (∑ ω : Fin k → Fin n, prodWeight p ω * negEntropyGen (iidMean z ω)) -
        negEntropyGen (∑ r, p r • z r) ≤
      (1 / (8 * (k : ℝ))) * (∑ i : Fin (m + 1), a i) *
        (1 - ∑ j : Fin (m + 1), (a j)⁻¹) ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmean_mem : ∀ ω : Fin k → Fin n, iidMean z ω ∈ convexHull ℝ S := fun ω ↦
    convexHull_min (fun _ h ↦ h) (convex_convexHull ℝ S)
      (kConvexHull_subset_convexHull k (convexHull ℝ S) (iidMean_mem_kConvexHull hk hz ω))
  have hcoord_bound : ∀ i : Fin (m + 1),
      (∑ ω : Fin k → Fin n, prodWeight p ω *
          (simplexEmbed (iidMean z ω) i * Real.log (simplexEmbed (iidMean z ω) i))) -
        simplexEmbed (∑ r, p r • z r) i * Real.log (simplexEmbed (∑ r, p r • z r) i) ≤
      (a i / (8 * (k : ℝ))) * (1 - ∑ j : Fin (m + 1), (a j)⁻¹) ^ 2 := fun i ↦ by
    have hconc := concaveOn_mul_log_sub_half_mul_sq (ha_pos i)
    have hmem : ∀ ω ∈ (Finset.univ : Finset (Fin k → Fin n)),
        simplexEmbed (iidMean z ω) i ∈ Set.Ici (1 / a i) := fun ω _ ↦ by
      rw [Set.mem_Ici, one_div]
      exact inv_le_simplexEmbed_of_mem_convexHull hS ha_bound (hmean_mem ω) i
    have hjensen := hconc.le_map_sum (fun ω _ ↦ prodWeight_nonneg hp ω) (sum_prodWeight hsum) hmem
    simp only [smul_eq_mul] at hjensen
    rw [sum_prodWeight_mul_simplexEmbed_iidMean hk z hsum i] at hjensen
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hjensen
    have hquad_pull :
        ∑ ω : Fin k → Fin n, prodWeight p ω * ((a i / 2) * simplexEmbed (iidMean z ω) i ^ 2) =
          (a i / 2) * ∑ ω : Fin k → Fin n,
            prodWeight p ω * simplexEmbed (iidMean z ω) i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      ring
    rw [hquad_pull] at hjensen
    have hstep1 :
        (∑ ω : Fin k → Fin n, prodWeight p ω *
            (simplexEmbed (iidMean z ω) i * Real.log (simplexEmbed (iidMean z ω) i))) -
          simplexEmbed (∑ r, p r • z r) i * Real.log (simplexEmbed (∑ r, p r • z r) i) ≤
        (a i / 2) *
          ((∑ ω : Fin k → Fin n, prodWeight p ω * simplexEmbed (iidMean z ω) i ^ 2) -
            simplexEmbed (∑ r, p r • z r) i ^ 2) := by
      linarith
    have hinv_sum : ∑ _j : Fin k, (k : ℝ)⁻¹ = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk0]
    have hemb : ∀ ω : Fin k → Fin n,
        simplexEmbed (iidMean z ω) i =
          (k : ℝ)⁻¹ * ∑ j : Fin k, simplexEmbed (z (ω j)) i := fun ω ↦ by
      have h1 : iidMean z ω = ∑ j : Fin k, ((k : ℝ)⁻¹) • z (ω j) := by
        rw [iidMean_def, Finset.smul_sum]
      rw [h1, simplexEmbed_convexComb (fun j ↦ z (ω j)) (fun _ ↦ (k : ℝ)⁻¹) hinv_sum i,
        ← Finset.mul_sum]
    have hvar_id :
        (∑ ω : Fin k → Fin n, prodWeight p ω * simplexEmbed (iidMean z ω) i ^ 2) -
            simplexEmbed (∑ r, p r • z r) i ^ 2 =
          (1 / (k : ℝ)) * ∑ r : Fin n,
            p r * (simplexEmbed (z r) i - ∑ s : Fin n, p s * simplexEmbed (z s) i) ^ 2 := by
      simp_rw [hemb]
      rw [simplexEmbed_convexComb z p hsum i]
      exact iidMean_second_moment_sub_sq hk (fun r ↦ simplexEmbed (z r) i) hsum
    have hpop :
        ∑ r : Fin n,
            p r * (simplexEmbed (z r) i - ∑ s : Fin n, p s * simplexEmbed (z s) i) ^ 2 ≤
          ((1 - ∑ j ∈ Finset.univ.erase i, (a j)⁻¹ - (a i)⁻¹) / 2) ^ 2 :=
      ProbabilityTheory.finset_variance_le_sq_of_bounded
        (s := Finset.univ) (p := p) (X := fun r ↦ simplexEmbed (z r) i)
        (fun r _ ↦ hp r) hsum
        (fun r _ ↦ simplexEmbed_mem_Icc_of_bound hS ha_bound (hz r) i)
    have hspan :
        1 - ∑ j ∈ Finset.univ.erase i, (a j)⁻¹ - (a i)⁻¹ =
          1 - ∑ j : Fin (m + 1), (a j)⁻¹ := by
      have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin (m + 1) ↦ (a j)⁻¹)
        (Finset.mem_univ i)
      linarith
    rw [hspan] at hpop
    have hstep2 :
        (a i / 2) *
          ((∑ ω : Fin k → Fin n, prodWeight p ω * simplexEmbed (iidMean z ω) i ^ 2) -
            simplexEmbed (∑ r, p r • z r) i ^ 2) ≤
        (a i / (8 * (k : ℝ))) * (1 - ∑ j : Fin (m + 1), (a j)⁻¹) ^ 2 := by
      rw [hvar_id]
      have hnonneg : 0 ≤ (a i / 2) * (1 / (k : ℝ)) :=
        mul_nonneg (div_nonneg (le_of_lt (ha_pos i)) (by norm_num))
          (div_nonneg (by norm_num) (le_of_lt hk_pos))
      calc (a i / 2) *
              ((1 / (k : ℝ)) * ∑ r : Fin n,
                p r * (simplexEmbed (z r) i - ∑ s : Fin n, p s * simplexEmbed (z s) i) ^ 2)
          = ((a i / 2) * (1 / (k : ℝ))) * ∑ r : Fin n,
              p r * (simplexEmbed (z r) i - ∑ s : Fin n, p s * simplexEmbed (z s) i) ^ 2 := by
            ring
        _ ≤ ((a i / 2) * (1 / (k : ℝ))) * ((1 - ∑ j : Fin (m + 1), (a j)⁻¹) / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hpop hnonneg
        _ = (a i / (8 * (k : ℝ))) * (1 - ∑ j : Fin (m + 1), (a j)⁻¹) ^ 2 := by ring
    exact le_trans hstep1 hstep2
  have hsum_lhs :
      (∑ ω : Fin k → Fin n, prodWeight p ω * negEntropyGen (iidMean z ω)) -
        negEntropyGen (∑ r, p r • z r) =
      ∑ i : Fin (m + 1),
        ((∑ ω : Fin k → Fin n, prodWeight p ω *
            (simplexEmbed (iidMean z ω) i * Real.log (simplexEmbed (iidMean z ω) i))) -
          simplexEmbed (∑ r, p r • z r) i * Real.log (simplexEmbed (∑ r, p r • z r) i)) := by
    simp_rw [negEntropyGen_def, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  rw [hsum_lhs]
  calc ∑ i : Fin (m + 1),
          ((∑ ω : Fin k → Fin n, prodWeight p ω *
              (simplexEmbed (iidMean z ω) i * Real.log (simplexEmbed (iidMean z ω) i))) -
            simplexEmbed (∑ r, p r • z r) i * Real.log (simplexEmbed (∑ r, p r • z r) i))
      ≤ ∑ i : Fin (m + 1), (a i / (8 * (k : ℝ))) * (1 - ∑ j : Fin (m + 1), (a j)⁻¹) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcoord_bound i
    _ = (1 / (8 * (k : ℝ))) * (∑ i : Fin (m + 1), a i) *
          (1 - ∑ j : Fin (m + 1), (a j)⁻¹) ^ 2 := by
        rw [← Finset.sum_mul]
        have hdiv : ∑ i : Fin (m + 1), a i / (8 * (k : ℝ)) =
            (1 / (8 * (k : ℝ))) * ∑ i : Fin (m + 1), a i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hdiv]

private lemma sum_inv_le_one_of_bound {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS_ne : S.Nonempty) (hS : S ⊆ interior (TauCeti.fullSimplex m))
    {a : Fin (m + 1) → ℝ}
    (ha_bound : ∀ p ∈ S, ∀ i, (simplexEmbed p i)⁻¹ ≤ a i) :
    ∑ j : Fin (m + 1), (a j)⁻¹ ≤ 1 := by
  obtain ⟨p₀, hp₀⟩ := hS_ne
  calc ∑ j : Fin (m + 1), (a j)⁻¹
      ≤ ∑ j : Fin (m + 1), simplexEmbed p₀ j :=
        Finset.sum_le_sum fun j _ ↦
          inv_le_simplexEmbed_of_mem_convexHull hS ha_bound (subset_convexHull ℝ S hp₀) j
    _ = 1 := sum_simplexEmbed p₀

private lemma entropy_gap_algebra_ineq {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha_pos : ∀ i, 0 < a i) (hinv_le : ∑ j : Fin (m + 1), (a j)⁻¹ ≤ 1) :
    (∑ i : Fin (m + 1), a i) * (1 - ∑ j : Fin (m + 1), (a j)⁻¹) ^ 2 ≤
      ∑ i : Fin (m + 1), a i * (1 - ∑ _j : Fin (m + 1), (a i)⁻¹) ^ 2 ∧
    ∑ i : Fin (m + 1), a i * (1 - ∑ _j : Fin (m + 1), (a i)⁻¹) ^ 2 ≤
      ∑ i : Fin (m + 1), a i := by
  let A : ℝ := ∑ i : Fin (m + 1), a i
  let S1 : ℝ := ∑ j : Fin (m + 1), (a j)⁻¹
  let c : ℝ := ((m + 1 : ℕ) : ℝ)
  have hmid :
      ∑ i : Fin (m + 1), a i * (1 - ∑ _j : Fin (m + 1), (a i)⁻¹) ^ 2 =
        A - c ^ 2 * (2 - S1) := by
    have hterm : ∀ i : Fin (m + 1),
        a i * (1 - ∑ _j : Fin (m + 1), (a i)⁻¹) ^ 2 =
          a i - 2 * c + c ^ 2 * (a i)⁻¹ := fun i ↦ by
      have ha0 : a i ≠ 0 := (ha_pos i).ne'
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change a i * (1 - c * (a i)⁻¹) ^ 2 = a i - 2 * c + c ^ 2 * (a i)⁻¹
      field_simp [ha0]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    change A - c * (2 * c) + c ^ 2 * S1 = A - c ^ 2 * (2 - S1)
    ring
  have hlhs : A * (1 - S1) ^ 2 = A - A * S1 * (2 - S1) := by ring
  have hcs : c ^ 2 ≤ A * S1 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m + 1)))
      (fun i ↦ Real.sqrt (a i)) (fun i ↦ (Real.sqrt (a i))⁻¹)
    have h1 : ∑ i : Fin (m + 1), Real.sqrt (a i) * (Real.sqrt (a i))⁻¹ = c := by
      have hmul : ∀ i : Fin (m + 1), Real.sqrt (a i) * (Real.sqrt (a i))⁻¹ = 1 := fun i ↦
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (ha_pos i)).ne'
      simp_rw [hmul]
      simp [c]
    have h2 : ∑ i : Fin (m + 1), Real.sqrt (a i) ^ 2 = A :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (le_of_lt (ha_pos i))
    have h3 : ∑ i : Fin (m + 1), ((Real.sqrt (a i))⁻¹) ^ 2 = S1 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [inv_pow, Real.sq_sqrt (le_of_lt (ha_pos i))]
    rwa [h1, h2, h3] at h
  have h2sub : 0 ≤ 2 - S1 := by linarith
  have hc2_nonneg : 0 ≤ c ^ 2 := sq_nonneg c
  rw [hmid]
  refine ⟨?_, ?_⟩
  · change A * (1 - S1) ^ 2 ≤ A - c ^ 2 * (2 - S1)
    rw [hlhs]
    nlinarith
  · change A - c ^ 2 * (2 - S1) ≤ A
    nlinarith

/-- The Jensen approximation gap set for `negEntropyGen` on `convexHull ℝ S` is bounded above
whenever inverse coordinates on `S` admit a finite upper bound `a`. -/
theorem jensenApproxGap_negEntropyGen_bddAbove_of_bound {m k : ℕ} (hk : 1 ≤ k)
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : S ⊆ interior (TauCeti.fullSimplex m))
    {a : Fin (m + 1) → ℝ} (ha_pos : ∀ i, 0 < a i)
    (ha_bound : ∀ p ∈ S, ∀ i, (simplexEmbed p i)⁻¹ ≤ a i) :
    BddAbove {r : ℝ | ∃ (n : ℕ) (z : Fin n → EuclideanSpace ℝ (Fin m)) (p : Fin n → ℝ),
      (∀ i, z i ∈ convexHull ℝ S) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∑ i, p i • z i) ∈ convexHull ℝ S ∧
      r = (∑ ω : Fin k → Fin n, prodWeight p ω * negEntropyGen (iidMean z ω)) -
        negEntropyGen (∑ i, p i • z i)} := by
  refine ⟨(1 / (8 * (k : ℝ))) * (∑ i : Fin (m + 1), a i) *
      (1 - ∑ j : Fin (m + 1), (a j)⁻¹) ^ 2, ?_⟩
  rintro r ⟨n, z, p, hz, hp, hsum, _, rfl⟩
  exact negEntropyGen_gap_pointwise_le hk hS ha_pos ha_bound hz hp hsum

/-- Jensen approximation gap bound for negative Shannon entropy given any coordinate-wise upper
bound `a` on `(simplexEmbed p i)⁻¹` for `p ∈ S`. Establishes the sharp Popoviciu bound together
with the two inequalities in the entropy gap lemma. -/
theorem jensen_gap_entropy_of_bound {m k : ℕ} (hk : 1 ≤ k)
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS_ne : S.Nonempty)
    (hS : S ⊆ interior (TauCeti.fullSimplex m))
    {a : Fin (m + 1) → ℝ} (ha_pos : ∀ i, 0 < a i)
    (ha_bound : ∀ p ∈ S, ∀ i, (simplexEmbed p i)⁻¹ ≤ a i) :
    jensenApproxGap k (convexHull ℝ S) negEntropyGen ≤
      (1 / (8 * (k : ℝ))) * (∑ i : Fin (m + 1), a i) *
        (1 - ∑ j : Fin (m + 1), (a j)⁻¹) ^ 2 ∧
    (1 / (8 * (k : ℝ))) * (∑ i : Fin (m + 1), a i) *
        (1 - ∑ j : Fin (m + 1), (a j)⁻¹) ^ 2 ≤
      (1 / (8 * (k : ℝ))) *
        ∑ i : Fin (m + 1), a i * (1 - ∑ _j : Fin (m + 1), (a i)⁻¹) ^ 2 ∧
    (1 / (8 * (k : ℝ))) *
        ∑ i : Fin (m + 1), a i * (1 - ∑ _j : Fin (m + 1), (a i)⁻¹) ^ 2 ≤
      (1 / (8 * (k : ℝ))) * ∑ i : Fin (m + 1), a i := by
  have h1 :
      jensenApproxGap k (convexHull ℝ S) negEntropyGen ≤
        (1 / (8 * (k : ℝ))) * (∑ i : Fin (m + 1), a i) *
          (1 - ∑ j : Fin (m + 1), (a j)⁻¹) ^ 2 :=
    jensenApproxGap_le hk hS_ne.convexHull fun n z p hz hp hsum _ ↦
      negEntropyGen_gap_pointwise_le hk hS ha_pos ha_bound hz hp hsum
  have hinv_le := sum_inv_le_one_of_bound hS_ne hS ha_bound
  have ⟨h2, h3⟩ := entropy_gap_algebra_ineq ha_pos hinv_le
  have hcoef : (0 : ℝ) ≤ 1 / (8 * (k : ℝ)) := by positivity
  refine ⟨h1, ?_, ?_⟩
  · calc (1 / (8 * (k : ℝ))) * (∑ i : Fin (m + 1), a i) *
            (1 - ∑ j : Fin (m + 1), (a j)⁻¹) ^ 2
        = (1 / (8 * (k : ℝ))) *
            ((∑ i : Fin (m + 1), a i) * (1 - ∑ j : Fin (m + 1), (a j)⁻¹) ^ 2) := by ring
      _ ≤ (1 / (8 * (k : ℝ))) *
            ∑ i : Fin (m + 1), a i * (1 - ∑ _j : Fin (m + 1), (a i)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 hcoef
  · exact mul_le_mul_of_nonneg_left h3 hcoef

private lemma sSup_inv_simplexEmbed_pos {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS_ne : S.Nonempty) (hS : S ⊆ interior (TauCeti.fullSimplex m))
    (hbdd : ∀ i : Fin (m + 1), BddAbove {r : ℝ | ∃ p ∈ S, r = (simplexEmbed p i)⁻¹})
    (i : Fin (m + 1)) :
    0 < sSup {r : ℝ | ∃ p ∈ S, r = (simplexEmbed p i)⁻¹} := by
  obtain ⟨p₀, hp₀⟩ := hS_ne
  have hpos : 0 < (simplexEmbed p₀ i)⁻¹ :=
    inv_pos.mpr ((Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex (hS hp₀))).1 i)
  exact lt_of_lt_of_le hpos (le_csSup (hbdd i) ⟨p₀, hp₀, rfl⟩)

private lemma inv_simplexEmbed_le_sSup {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hbdd : ∀ i : Fin (m + 1), BddAbove {r : ℝ | ∃ p ∈ S, r = (simplexEmbed p i)⁻¹})
    {p : EuclideanSpace ℝ (Fin m)} (hp : p ∈ S) (i : Fin (m + 1)) :
    (simplexEmbed p i)⁻¹ ≤ sSup {r : ℝ | ∃ q ∈ S, r = (simplexEmbed q i)⁻¹} :=
  le_csSup (hbdd i) ⟨p, hp, rfl⟩

/-- Boundedness of the Jensen approximation gap set for `negEntropyGen` on `convexHull ℝ S`
when each coordinate inverse is bounded above on `S`. -/
theorem jensenApproxGap_negEntropyGen_bddAbove {m k : ℕ} (hk : 1 ≤ k)
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS_ne : S.Nonempty)
    (hS : S ⊆ interior (TauCeti.fullSimplex m))
    (hbdd : ∀ i : Fin (m + 1), BddAbove {r : ℝ | ∃ p ∈ S, r = (simplexEmbed p i)⁻¹}) :
    BddAbove {r : ℝ | ∃ (n : ℕ) (z : Fin n → EuclideanSpace ℝ (Fin m)) (p : Fin n → ℝ),
      (∀ i, z i ∈ convexHull ℝ S) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∑ i, p i • z i) ∈ convexHull ℝ S ∧
      r = (∑ ω : Fin k → Fin n, prodWeight p ω * negEntropyGen (iidMean z ω)) -
        negEntropyGen (∑ i, p i • z i)} :=
  jensenApproxGap_negEntropyGen_bddAbove_of_bound hk hS
    (sSup_inv_simplexEmbed_pos hS_ne hS hbdd)
    (fun _ hp i ↦ inv_simplexEmbed_le_sSup hbdd hp i)

/-- Jensen approximation gap bound for negative Shannon entropy with exact coordinate suprema
`a i = sSup {r | ∃ p ∈ S, r = (simplexEmbed p i)⁻¹}`. -/
theorem jensen_gap_entropy {m k : ℕ} (hk : 1 ≤ k)
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS_ne : S.Nonempty)
    (hS : S ⊆ interior (TauCeti.fullSimplex m))
    (hbdd : ∀ i : Fin (m + 1), BddAbove {r : ℝ | ∃ p ∈ S, r = (simplexEmbed p i)⁻¹}) :
    let a : Fin (m + 1) → ℝ := fun i ↦ sSup {r : ℝ | ∃ p ∈ S, r = (simplexEmbed p i)⁻¹}
    jensenApproxGap k (convexHull ℝ S) negEntropyGen ≤
      (1 / (8 * (k : ℝ))) * (∑ i : Fin (m + 1), a i) *
        (1 - ∑ j : Fin (m + 1), (a j)⁻¹) ^ 2 ∧
    (1 / (8 * (k : ℝ))) * (∑ i : Fin (m + 1), a i) *
        (1 - ∑ j : Fin (m + 1), (a j)⁻¹) ^ 2 ≤
      (1 / (8 * (k : ℝ))) *
        ∑ i : Fin (m + 1), a i * (1 - ∑ _j : Fin (m + 1), (a i)⁻¹) ^ 2 ∧
    (1 / (8 * (k : ℝ))) *
        ∑ i : Fin (m + 1), a i * (1 - ∑ _j : Fin (m + 1), (a i)⁻¹) ^ 2 ≤
      (1 / (8 * (k : ℝ))) * ∑ i : Fin (m + 1), a i :=
  jensen_gap_entropy_of_bound hk hS_ne hS
    (sSup_inv_simplexEmbed_pos hS_ne hS hbdd)
    (fun _ hp i ↦ inv_simplexEmbed_le_sSup hbdd hp i)

end JensenGapEntropy

/-! ### Functional Jensen Approximation Gap Corollary -/

section FunctionalJensenGap

private lemma eval_mem_convexHull_image {X : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {F : Set (X → V)} {g : X → V} (hg : g ∈ convexHull ℝ F) (x : X) :
    g x ∈ convexHull ℝ ((fun f : X → V ↦ f x) '' F) := by
  obtain ⟨n, z, p, hz, hp, hsum, rfl⟩ := mem_convexHull_iff_exists_fin.mp hg
  rw [mem_convexHull_iff_exists_fin]
  refine ⟨n, fun i ↦ z i x, p, fun i ↦ ⟨z i, hz i, rfl⟩, hp, hsum, ?_⟩
  simp

private lemma expNegEntropy_gap_pointwise_le {X : Type*} [Fintype X] {m n k : ℕ} (hk : 1 ≤ k)
    (P : PMF X) {F : Set (X → EuclideanSpace ℝ (Fin m))}
    (hF_ne : F.Nonempty) (hF : ∀ f ∈ F, ∀ x, f x ∈ interior (TauCeti.fullSimplex m))
    {a : X → Fin (m + 1) → ℝ} (ha_pos : ∀ x i, 0 < a x i)
    (ha_bound : ∀ x, ∀ f ∈ F, ∀ i, (simplexEmbed (f x) i)⁻¹ ≤ a x i)
    {z : Fin n → X → EuclideanSpace ℝ (Fin m)} {p : Fin n → ℝ}
    (hz : ∀ r, z r ∈ convexHull ℝ F) (hp : ∀ r, 0 ≤ p r) (hsum : ∑ r, p r = 1) :
    (∑ ω : Fin k → Fin n, prodWeight p ω * expNegEntropy P (iidMean z ω)) -
        expNegEntropy P (∑ r, p r • z r) ≤
      (1 / (8 * (k : ℝ))) * ∑ i : Fin (m + 1), expPMF P (fun x ↦ a x i) := by
  have hpoint : ∀ x : X,
      (∑ ω : Fin k → Fin n, prodWeight p ω * negEntropyGen (iidMean z ω x)) -
          negEntropyGen ((∑ r, p r • z r) x) ≤
        (1 / (8 * (k : ℝ))) * ∑ i : Fin (m + 1), a x i := fun x ↦ by
    let Fx : Set (EuclideanSpace ℝ (Fin m)) := (fun f : X → EuclideanSpace ℝ (Fin m) ↦ f x) '' F
    have hFx_ne : Fx.Nonempty := hF_ne.image _
    have hFx_sub : Fx ⊆ interior (TauCeti.fullSimplex m) := by
      rintro _ ⟨f, hf, rfl⟩
      exact hF f hf x
    have hax_bound : ∀ q ∈ Fx, ∀ i, (simplexEmbed q i)⁻¹ ≤ a x i := by
      rintro _ ⟨f, hf, rfl⟩ i
      exact ha_bound x f hf i
    have hzx : ∀ r, z r x ∈ convexHull ℝ Fx := fun r ↦ eval_mem_convexHull_image (hz r) x
    have h1 := negEntropyGen_gap_pointwise_le hk hFx_sub (ha_pos x) hax_bound hzx hp hsum
    have hinv_le := sum_inv_le_one_of_bound hFx_ne hFx_sub hax_bound
    have ⟨h2, h3⟩ := entropy_gap_algebra_ineq (ha_pos x) hinv_le
    have hcoef : (0 : ℝ) ≤ 1 / (8 * (k : ℝ)) := by positivity
    have hle :
        (1 / (8 * (k : ℝ))) * (∑ i : Fin (m + 1), a x i) *
            (1 - ∑ j : Fin (m + 1), (a x j)⁻¹) ^ 2 ≤
          (1 / (8 * (k : ℝ))) * ∑ i : Fin (m + 1), a x i := by
      calc (1 / (8 * (k : ℝ))) * (∑ i : Fin (m + 1), a x i) *
              (1 - ∑ j : Fin (m + 1), (a x j)⁻¹) ^ 2
          = (1 / (8 * (k : ℝ))) *
              ((∑ i : Fin (m + 1), a x i) * (1 - ∑ j : Fin (m + 1), (a x j)⁻¹) ^ 2) := by ring
        _ ≤ (1 / (8 * (k : ℝ))) * ∑ i : Fin (m + 1), a x i :=
            mul_le_mul_of_nonneg_left (le_trans h2 h3) hcoef
    have hmean_x : ∀ ω : Fin k → Fin n, iidMean z ω x = iidMean (fun r ↦ z r x) ω := fun ω ↦ by
      simp [iidMean_def]
    have hsum_x : (∑ r : Fin n, p r • z r) x = ∑ r : Fin n, p r • z r x := by simp
    simp_rw [hmean_x, hsum_x]
    exact le_trans h1 hle
  have hlhs :
      (∑ ω : Fin k → Fin n, prodWeight p ω * expNegEntropy P (iidMean z ω)) -
          expNegEntropy P (∑ r, p r • z r) =
        expPMF P (fun x ↦
          (∑ ω : Fin k → Fin n, prodWeight p ω * negEntropyGen (iidMean z ω x)) -
            negEntropyGen ((∑ r, p r • z r) x)) := by
    rw [expPMF_sub, expNegEntropy_def]
    congr 1
    simp_rw [expNegEntropy_def, expPMF_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
    ring
  have hrhs :
      expPMF P (fun x ↦ (1 / (8 * (k : ℝ))) * ∑ i : Fin (m + 1), a x i) =
        (1 / (8 * (k : ℝ))) * ∑ i : Fin (m + 1), expPMF P (fun x ↦ a x i) := by
    rw [expPMF_mul_left]
    congr 1
    simp_rw [expPMF_def, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hlhs, ← hrhs]
  exact expPMF_mono P hpoint

/-- Boundedness of the functional Jensen approximation gap set for `expNegEntropy P` on
`convexHull ℝ F`. -/
theorem jensenApproxGap_expNegEntropy_bddAbove {X : Type*} [Fintype X] {m k : ℕ} (hk : 1 ≤ k)
    (P : PMF X) {F : Set (X → EuclideanSpace ℝ (Fin m))}
    (hF_ne : F.Nonempty) (hF : ∀ f ∈ F, ∀ x, f x ∈ interior (TauCeti.fullSimplex m))
    (hbdd : ∀ x i, BddAbove {r : ℝ | ∃ f ∈ F, r = (simplexEmbed (f x) i)⁻¹}) :
    BddAbove {r : ℝ | ∃ (n : ℕ) (z : Fin n → X → EuclideanSpace ℝ (Fin m)) (p : Fin n → ℝ),
      (∀ i, z i ∈ convexHull ℝ F) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∑ i, p i • z i) ∈ convexHull ℝ F ∧
      r = (∑ ω : Fin k → Fin n, prodWeight p ω * expNegEntropy P (iidMean z ω)) -
        expNegEntropy P (∑ i, p i • z i)} := by
  let a : X → Fin (m + 1) → ℝ :=
    fun x i ↦ sSup {r : ℝ | ∃ f ∈ F, r = (simplexEmbed (f x) i)⁻¹}
  have ha_pos : ∀ x i, 0 < a x i := fun x i ↦ by
    obtain ⟨f₀, hf₀⟩ := hF_ne
    have hpos : 0 < (simplexEmbed (f₀ x) i)⁻¹ :=
      inv_pos.mpr
        ((Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex (hF f₀ hf₀ x))).1 i)
    exact lt_of_lt_of_le hpos (le_csSup (hbdd x i) ⟨f₀, hf₀, rfl⟩)
  have ha_bound : ∀ x, ∀ f ∈ F, ∀ i, (simplexEmbed (f x) i)⁻¹ ≤ a x i :=
    fun x f hf i ↦ le_csSup (hbdd x i) ⟨f, hf, rfl⟩
  refine ⟨(1 / (8 * (k : ℝ))) * ∑ i : Fin (m + 1), expPMF P (fun x ↦ a x i), ?_⟩
  rintro r ⟨n, z, p, hz, hp, hsum, _, rfl⟩
  exact expNegEntropy_gap_pointwise_le hk P hF_ne hF ha_pos ha_bound hz hp hsum

/-- Functional Jensen approximation gap corollary: for a class `F` of reduced-simplex predictors
over a finite domain `X` with finite expected inverse-coordinate suprema
`ρ i = E_X [sup_{f ∈ F} (1 / f_i(X))]`, the Jensen approximation gap of `expNegEntropy P` on
`convexHull ℝ F` is at most `(1 / (8 * k)) * ∑ i, ρ i`. -/
theorem jensen_gap_entropy_func {X : Type*} [Fintype X] {m k : ℕ} (hk : 1 ≤ k)
    (P : PMF X) {F : Set (X → EuclideanSpace ℝ (Fin m))}
    (hF_ne : F.Nonempty) (hF : ∀ f ∈ F, ∀ x, f x ∈ interior (TauCeti.fullSimplex m))
    (hbdd : ∀ x i, BddAbove {r : ℝ | ∃ f ∈ F, r = (simplexEmbed (f x) i)⁻¹}) :
    let ρ : Fin (m + 1) → ℝ :=
      fun i ↦ expPMF P (fun x ↦ sSup {r : ℝ | ∃ f ∈ F, r = (simplexEmbed (f x) i)⁻¹})
    jensenApproxGap k (convexHull ℝ F) (expNegEntropy P) ≤
      (1 / (8 * (k : ℝ))) * ∑ i : Fin (m + 1), ρ i := by
  let a : X → Fin (m + 1) → ℝ :=
    fun x i ↦ sSup {r : ℝ | ∃ f ∈ F, r = (simplexEmbed (f x) i)⁻¹}
  have ha_pos : ∀ x i, 0 < a x i := fun x i ↦ by
    obtain ⟨f₀, hf₀⟩ := hF_ne
    have hpos : 0 < (simplexEmbed (f₀ x) i)⁻¹ :=
      inv_pos.mpr
        ((Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex (hF f₀ hf₀ x))).1 i)
    exact lt_of_lt_of_le hpos (le_csSup (hbdd x i) ⟨f₀, hf₀, rfl⟩)
  have ha_bound : ∀ x, ∀ f ∈ F, ∀ i, (simplexEmbed (f x) i)⁻¹ ≤ a x i :=
    fun x f hf i ↦ le_csSup (hbdd x i) ⟨f, hf, rfl⟩
  exact jensenApproxGap_le hk hF_ne.convexHull fun n z p hz hp hsum _ ↦
    expNegEntropy_gap_pointwise_le hk P hF_ne hF ha_pos ha_bound hz hp hsum

end FunctionalJensenGap

end Papers.arxiv_2501_19105

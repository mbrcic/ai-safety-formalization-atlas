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

public import Papers.arxiv_2501_19105.Defs
public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import PaperLib.Compat.BinaryPinsker
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Multi-Class KL Divergence as a Bregman Divergence

Formalizes the multi-class negative Shannon entropy generator on the reduced open simplex,
its logit dual map, its log-sum-exp Legendre dual and softmax gradient, boundary steepness,
Pinsker's inequality and sequential consistency of multi-class KL divergence, the $\ell_\infty$
log-ratio bound in terms of KL divergence, and coordinate-chart invariance across all simplex
projections. All results are proved under standard Lean axioms.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2501_19105

/-! ### Multi-Class Logit, Log-Sum-Exp, and Reduced Softmax -/

section MultiClassDualMaps

/-- Multi-class logit map $\sigma^{-1} : \mathbb{R}^m \to \mathbb{R}^m$ sending $p$ to
$(\log(p_i / (1 - \sum_j p_j)))_{i=1}^m$. -/
noncomputable def multiLogit {m : ℕ} (p : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ Real.log (p i / (1 - ∑ j : Fin m, p j)))

theorem multiLogit_def {m : ℕ} (p : EuclideanSpace ℝ (Fin m)) :
    multiLogit p = WithLp.toLp 2 (fun i ↦ Real.log (p i / (1 - ∑ j : Fin m, p j))) := by
  rfl

@[simp]
theorem multiLogit_apply {m : ℕ} (p : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    multiLogit p i = Real.log (p i / (1 - ∑ j : Fin m, p j)) := by
  rfl

/-- Reduced log-sum-exp function $\psi^*(u) = \log(1 + \sum_{i=1}^m e^{u_i})$. -/
noncomputable def logSumExp {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.log (1 + ∑ i : Fin m, Real.exp (u i))

theorem logSumExp_def {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    logSumExp u = Real.log (1 + ∑ i : Fin m, Real.exp (u i)) := by
  rfl

/-- Reduced softmax map $\sigma : \mathbb{R}^m \to \mathbb{R}^m$ sending $u$ to
$(e^{u_i} / (1 + \sum_j e^{u_j}))_{i=1}^m$. -/
noncomputable def softmaxReduced {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ Real.exp (u i) / (1 + ∑ j : Fin m, Real.exp (u j)))

theorem softmaxReduced_def {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    softmaxReduced u =
      WithLp.toLp 2 (fun i ↦ Real.exp (u i) / (1 + ∑ j : Fin m, Real.exp (u j))) := by
  rfl

@[simp]
theorem softmaxReduced_apply {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    softmaxReduced u i = Real.exp (u i) / (1 + ∑ j : Fin m, Real.exp (u j)) := by
  rfl

private lemma one_add_sum_exp_pos {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    0 < 1 + ∑ i : Fin m, Real.exp (u i) := by
  have hsum : 0 ≤ ∑ i : Fin m, Real.exp (u i) :=
    Finset.sum_nonneg fun i _ ↦ (Real.exp_pos (u i)).le
  linarith

private lemma one_sub_sum_softmaxReduced {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    1 - ∑ i : Fin m, softmaxReduced u i = 1 / (1 + ∑ j : Fin m, Real.exp (u j)) := by
  have hden : (0 : ℝ) < 1 + ∑ j : Fin m, Real.exp (u j) := one_add_sum_exp_pos u
  simp only [softmaxReduced_apply, ← Finset.sum_div]
  field_simp [hden.ne']
  ring

/-- Reduced softmax always maps into the open reduced simplex. -/
theorem softmaxReduced_mem_interior_fullSimplex {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    softmaxReduced u ∈ interior (TauCeti.fullSimplex m) := by
  rw [TauCeti.mem_interior_fullSimplex_iff]
  have hden : (0 : ℝ) < 1 + ∑ j : Fin m, Real.exp (u j) := one_add_sum_exp_pos u
  refine ⟨fun i ↦ div_pos (Real.exp_pos (u i)) hden, ?_⟩
  have h := one_sub_sum_softmaxReduced u
  have hpos : (0 : ℝ) < 1 / (1 + ∑ j : Fin m, Real.exp (u j)) := div_pos zero_lt_one hden
  linarith

/-- The multi-class logit is a left inverse to reduced softmax. -/
theorem multiLogit_softmaxReduced {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    multiLogit (softmaxReduced u) = u := by
  ext i
  have hden : (0 : ℝ) < 1 + ∑ j : Fin m, Real.exp (u j) := one_add_sum_exp_pos u
  rw [multiLogit_apply, one_sub_sum_softmaxReduced, softmaxReduced_apply]
  rw [div_div_div_cancel_right₀ hden.ne', div_one, Real.log_exp]

/-- Reduced softmax is a left inverse to the multi-class logit on the open reduced simplex. -/
theorem softmaxReduced_multiLogit {m : ℕ} {p : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ interior (TauCeti.fullSimplex m)) :
    softmaxReduced (multiLogit p) = p := by
  rw [TauCeti.mem_interior_fullSimplex_iff] at hp
  have hlast : 0 < 1 - ∑ j : Fin m, p j := by linarith [hp.2]
  have hexp : ∀ j : Fin m, Real.exp (multiLogit p j) = p j / (1 - ∑ k : Fin m, p k) := fun j ↦ by
    rw [multiLogit_apply, Real.exp_log (div_pos (hp.1 j) hlast)]
  have hden : 1 + ∑ j : Fin m, Real.exp (multiLogit p j) = 1 / (1 - ∑ k : Fin m, p k) := by
    simp_rw [hexp, ← Finset.sum_div]
    field_simp [hlast.ne']
    ring
  ext i
  rw [softmaxReduced_apply, hexp i, hden, div_div_div_cancel_right₀ hlast.ne', div_one]

end MultiClassDualMaps

/-! ### Negative Entropy as a Bregman Generator -/

section NegEntropyGenerator

private lemma negEntropyGen_eq_split {m : ℕ} (p : EuclideanSpace ℝ (Fin m)) :
    negEntropyGen p =
      (∑ i : Fin m, p i * Real.log (p i)) +
        (1 - ∑ i : Fin m, p i) * Real.log (1 - ∑ i : Fin m, p i) := by
  rw [negEntropyGen_def, Fin.sum_univ_castSucc]
  simp only [simplexEmbed_castSucc, simplexEmbed_last]

private lemma hasDerivAt_mul_log {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log x + 1) x := by
  have h := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx)
  simpa [one_mul, mul_inv_cancel₀ hx] using h

private lemma hasFDerivAt_coord {m : ℕ} (i : Fin m) (p : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin m) ↦ q i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma contDiffOn_coord {m : ℕ} (i : Fin m) (s : Set (EuclideanSpace ℝ (Fin m))) :
    ContDiffOn ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) ↦ q i) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn

private lemma simplexEmbed_convex_comb {m : ℕ} (x y : EuclideanSpace ℝ (Fin m))
    {a b : ℝ} (hab : a + b = 1) (i : Fin (m + 1)) :
    simplexEmbed (a • x + b • y) i = a * simplexEmbed x i + b * simplexEmbed y i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [simplexEmbed_last, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : 1 = a + b := hab.symm
    linarith
  · simp only [simplexEmbed_castSucc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- The gradient of negative Shannon entropy on the open reduced simplex is `multiLogit`. -/
theorem hasGradientAt_negEntropyGen {m : ℕ} {p : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ interior (TauCeti.fullSimplex m)) :
    HasGradientAt negEntropyGen (multiLogit p) p := by
  rw [TauCeti.mem_interior_fullSimplex_iff] at hp
  have hlast : 0 < 1 - ∑ j : Fin m, p j := by linarith [hp.2]
  have hcoord : ∀ i : Fin m,
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin m) ↦ q i * Real.log (q i))
        ((Real.log (p i) + 1) • EuclideanSpace.proj (𝕜 := ℝ) i) p := fun i ↦ by
    have h := (hasDerivAt_mul_log (hp.1 i).ne').comp_hasFDerivAt p (hasFDerivAt_coord i p)
    exact h
  have hsum : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, q i * Real.log (q i))
      (∑ i : Fin m, (Real.log (p i) + 1) • EuclideanSpace.proj (𝕜 := ℝ) i) p :=
    HasFDerivAt.fun_sum fun i _ ↦ hcoord i
  have hlin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin m) ↦ 1 - ∑ i : Fin m, q i)
      (-(∑ i : Fin m, EuclideanSpace.proj (𝕜 := ℝ) i)) p := by
    have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin m) ↦ (1 : ℝ)) 0 p :=
      hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p
    have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, q i)
        (∑ i : Fin m, EuclideanSpace.proj (𝕜 := ℝ) i) p :=
      HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_coord i p
    simpa only [zero_sub] using h1.fun_sub h2
  have hlastDeriv : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin m) ↦
        (1 - ∑ i : Fin m, q i) * Real.log (1 - ∑ i : Fin m, q i))
      ((Real.log (1 - ∑ i : Fin m, p i) + 1) • -(∑ i : Fin m, EuclideanSpace.proj (𝕜 := ℝ) i))
      p := by
    have h := (hasDerivAt_mul_log hlast.ne').comp_hasFDerivAt p hlin
    exact h
  have htot := hsum.fun_add hlastDeriv
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : negEntropyGen = fun q : EuclideanSpace ℝ (Fin m) ↦
      (∑ i : Fin m, q i * Real.log (q i)) +
        (1 - ∑ i : Fin m, q i) * Real.log (1 - ∑ i : Fin m, q i) := by
    ext q; exact negEntropyGen_eq_split q
  rw [hfun]
  refine htot.congr_fderiv (Eq.symm ?_)
  ext v
  have hproj : ∀ i : Fin m, EuclideanSpace.proj (𝕜 := ℝ) i v = v i := fun _ ↦ rfl
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, add_apply, sum_apply, smul_apply, neg_apply, hproj, smul_eq_mul, multiLogit_apply]
  have hlog : ∀ i : Fin m,
      v i * Real.log (p i / (1 - ∑ j : Fin m, p j)) =
        (Real.log (p i) + 1) * v i - (Real.log (1 - ∑ j : Fin m, p j) + 1) * v i := fun i ↦ by
    rw [Real.log_div (hp.1 i).ne' hlast.ne']
    ring
  simp_rw [hlog, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Negative Shannon entropy is continuously differentiable on the open reduced simplex. -/
theorem contDiffOn_negEntropyGen (m : ℕ) :
    ContDiffOn ℝ 1 negEntropyGen (interior (TauCeti.fullSimplex m)) := by
  have hfun : negEntropyGen = fun q : EuclideanSpace ℝ (Fin m) ↦
      (∑ i : Fin m, q i * Real.log (q i)) +
        (1 - ∑ i : Fin m, q i) * Real.log (1 - ∑ i : Fin m, q i) := by
    ext q; exact negEntropyGen_eq_split q
  rw [hfun]
  have h1 : ContDiffOn ℝ 1
      (fun q : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, q i * Real.log (q i))
      (interior (TauCeti.fullSimplex m)) := by
    refine ContDiffOn.sum fun i _ ↦ ?_
    have hproj := contDiffOn_coord i (interior (TauCeti.fullSimplex m))
    exact hproj.mul
      (hproj.log fun q hq ↦ ((TauCeti.mem_interior_fullSimplex_iff.mp hq).1 i).ne')
  have h2 : ContDiffOn ℝ 1
      (fun q : EuclideanSpace ℝ (Fin m) ↦
        (1 - ∑ i : Fin m, q i) * Real.log (1 - ∑ i : Fin m, q i))
      (interior (TauCeti.fullSimplex m)) := by
    have hlin : ContDiffOn ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) ↦ 1 - ∑ i : Fin m, q i)
        (interior (TauCeti.fullSimplex m)) :=
      contDiffOn_const.sub
        (ContDiffOn.sum fun i _ ↦ contDiffOn_coord i (interior (TauCeti.fullSimplex m)))
    exact hlin.mul (hlin.log fun q hq ↦ by
      linarith [(TauCeti.mem_interior_fullSimplex_iff.mp hq).2])
  exact h1.add h2

/-- Negative Shannon entropy is continuous on the closed reduced simplex. -/
theorem continuousOn_negEntropyGen_closure (m : ℕ) :
    ContinuousOn negEntropyGen (TauCeti.fullSimplex m) := by
  have hcont : Continuous (negEntropyGen (m := m)) := by
    have hfun : negEntropyGen = fun q : EuclideanSpace ℝ (Fin m) ↦
        (∑ i : Fin m, q i * Real.log (q i)) +
          (1 - ∑ i : Fin m, q i) * Real.log (1 - ∑ i : Fin m, q i) := by
      ext q; exact negEntropyGen_eq_split q
    rw [hfun]
    have hcoord : ∀ i : Fin m, Continuous (fun q : EuclideanSpace ℝ (Fin m) ↦ q i) := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have h1 : Continuous
        (fun q : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, q i * Real.log (q i)) := by
      have hterm : ∀ i : Fin m,
          Continuous (fun q : EuclideanSpace ℝ (Fin m) ↦ q i * Real.log (q i)) := fun i ↦
        Real.continuous_mul_log.comp (hcoord i)
      fun_prop
    have h2 : Continuous (fun q : EuclideanSpace ℝ (Fin m) ↦
        (1 - ∑ i : Fin m, q i) * Real.log (1 - ∑ i : Fin m, q i)) := by
      have hlin : Continuous (fun q : EuclideanSpace ℝ (Fin m) ↦ 1 - ∑ i : Fin m, q i) := by
        fun_prop
      exact Real.continuous_mul_log.comp hlin
    exact h1.add h2
  exact hcont.continuousOn

/-- Negative Shannon entropy is convex on the closed reduced simplex. -/
theorem convexOn_negEntropyGen_closure (m : ℕ) :
    ConvexOn ℝ (TauCeti.fullSimplex m) negEntropyGen := by
  refine ⟨TauCeti.convex_fullSimplex m, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [negEntropyGen_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [simplexEmbed_convex_comb x y hab i]
  have hx' : 0 ≤ simplexEmbed x i := (isProbDist_simplexEmbed hx).nonneg i
  have hy' : 0 ≤ simplexEmbed y i := (isProbDist_simplexEmbed hy).nonneg i
  exact Real.convexOn_mul_log.2 hx' hy' ha hb hab

/-- Negative Shannon entropy is strictly convex on the open reduced simplex. -/
theorem strictConvexOn_negEntropyGen (m : ℕ) :
    StrictConvexOn ℝ (interior (TauCeti.fullSimplex m)) negEntropyGen := by
  refine ⟨(TauCeti.convex_fullSimplex m).interior, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [negEntropyGen_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hex : ∃ j : Fin m, x j ≠ y j := by
    by_contra h
    push Not at h
    exact hxy (by ext j; exact h j)
  obtain ⟨j, hj⟩ := hex
  have hx0 : ∀ i, 0 ≤ simplexEmbed x i := fun i ↦
    ((Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex hx)).1 i).le
  have hy0 : ∀ i, 0 ≤ simplexEmbed y i := fun i ↦
    ((Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex hy)).1 i).le
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j.castSucc, Finset.mem_univ _, ?_⟩
  · rw [simplexEmbed_convex_comb x y hab i]
    exact Real.convexOn_mul_log.2 (hx0 i) (hy0 i) ha.le hb.le hab
  · rw [simplexEmbed_convex_comb x y hab j.castSucc]
    have hne : simplexEmbed x j.castSucc ≠ simplexEmbed y j.castSucc := by
      simpa [simplexEmbed_castSucc] using hj
    exact Real.strictConvexOn_mul_log.2 (hx0 j.castSucc) (hy0 j.castSucc) hne ha hb hab

/-- The Bregman divergence generated by negative Shannon entropy equals multi-class KL divergence
for any $p \in \overline{\mathring{\Delta}}^m$ and $q \in \mathring{\Delta}^m$. -/
theorem bregmanDivergence_negEntropyGen_eq_discreteKLDiv {m : ℕ}
    {p q : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ TauCeti.fullSimplex m) (hq : q ∈ interior (TauCeti.fullSimplex m)) :
    bregmanDivergence negEntropyGen p q =
      InformationTheory.discreteKLDiv (simplexEmbed p) (simplexEmbed q) := by
  have hfderiv := (hasGradientAt_negEntropyGen hq).hasFDerivAt
  rw [hfderiv.bregmanDivergence_eq p]
  have hP := isProbDist_simplexEmbed hp
  have hQ := Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex hq)
  have hq' := TauCeti.mem_interior_fullSimplex_iff.mp hq
  have hlastQ : 0 < 1 - ∑ j : Fin m, q j := by linarith [hq'.2]
  have hinner :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (multiLogit q)) (p - q) =
        ∑ i : Fin (m + 1),
          (simplexEmbed p i - simplexEmbed q i) * Real.log (simplexEmbed q i) := by
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, multiLogit_apply,
      simplexEmbed_castSucc, simplexEmbed_last]
    have hterm : ∀ j : Fin m,
        (p j - q j) * Real.log (q j / (1 - ∑ k : Fin m, q k)) =
          (p j - q j) * Real.log (q j) - (p j - q j) * Real.log (1 - ∑ k : Fin m, q k) :=
      fun j ↦ by rw [Real.log_div (hq'.1 j).ne' hlastQ.ne']; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
    ring
  rw [hinner, negEntropyGen_def, negEntropyGen_def, InformationTheory.discreteKLDiv_eq_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hP.nonneg i) with hPi | hPi
  · rw [← hPi]; simp
  · rw [Real.log_div hPi.ne' (hQ.1 i).ne']; ring

/-- Boundary steepness (essential smoothness) of negative Shannon entropy: directional
derivatives along segments from any boundary point into the open reduced simplex tend to
$-\infty$. -/
theorem negEntropyGen_steep {m : ℕ} {b u : EuclideanSpace ℝ (Fin m)}
    (hb : b ∈ frontier (interior (TauCeti.fullSimplex m)))
    (hu : u ∈ interior (TauCeti.fullSimplex m)) :
    Tendsto (fun t : ℝ ↦ (negEntropyGen ((1 - t) • b + t • u) - negEntropyGen b) / t)
      (𝓝[>] 0) atBot := by
  have hfront : frontier (interior (TauCeti.fullSimplex m)) =
      TauCeti.fullSimplex m \ interior (TauCeti.fullSimplex m) := by
    rw [frontier, TauCeti.closure_interior_fullSimplex, isOpen_interior.interior_eq]
  rw [hfront] at hb
  have hb_closed : b ∈ TauCeti.fullSimplex m := hb.1
  have hb_not_open : b ∉ interior (TauCeti.fullSimplex m) := hb.2
  have hB : ProbabilityTheory.IsProbDist (simplexEmbed b) := isProbDist_simplexEmbed hb_closed
  have hU : ∀ i : Fin (m + 1), 0 < simplexEmbed u i :=
    (Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex hu)).1
  have hex_zero : ∃ i₀ : Fin (m + 1), simplexEmbed b i₀ = 0 := by
    by_contra hall
    push Not at hall
    apply hb_not_open
    rw [TauCeti.mem_interior_fullSimplex_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · have h1 : 0 ≤ b j := by simpa [simplexEmbed_castSucc] using hB.nonneg j.castSucc
      have h2 : b j ≠ 0 := by simpa [simplexEmbed_castSucc] using hall j.castSucc
      exact lt_of_le_of_ne h1 (Ne.symm h2)
    · have hlast : 0 < simplexEmbed b (Fin.last m) :=
        lt_of_le_of_ne (hB.nonneg (Fin.last m)) (Ne.symm (hall (Fin.last m)))
      rw [simplexEmbed_last] at hlast
      linarith
  obtain ⟨i₀, hi₀⟩ := hex_zero
  let φ : ℝ → ℝ := fun s ↦ s * Real.log s
  let C : ℝ := ∑ i ∈ Finset.univ.erase i₀, (φ (simplexEmbed u i) - φ (simplexEmbed b i))
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (negEntropyGen ((1 - t) • b + t • u) - negEntropyGen b) / t ≤
        simplexEmbed u i₀ * Real.log (t * simplexEmbed u i₀) + C := by
    have hmem : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have h1t : 0 ≤ 1 - t := by linarith
    have hdiff : (negEntropyGen ((1 - t) • b + t • u) - negEntropyGen b) / t =
        ∑ i : Fin (m + 1),
          (φ ((1 - t) * simplexEmbed b i + t * simplexEmbed u i) - φ (simplexEmbed b i)) / t := by
      simp only [negEntropyGen_def, ← Finset.sum_sub_distrib, Finset.sum_div, φ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [simplexEmbed_convex_comb b u (by ring) i]
    rw [hdiff, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hfirst :
        (φ ((1 - t) * simplexEmbed b i₀ + t * simplexEmbed u i₀) - φ (simplexEmbed b i₀)) / t =
          simplexEmbed u i₀ * Real.log (t * simplexEmbed u i₀) := by
      simp only [hi₀, mul_zero, zero_mul, zero_add, sub_zero, φ]
      field_simp [ht0.ne']
    rw [hfirst]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
    have hconv : φ ((1 - t) * simplexEmbed b i + t * simplexEmbed u i) ≤
        (1 - t) * φ (simplexEmbed b i) + t * φ (simplexEmbed u i) :=
      Real.convexOn_mul_log.2 (hB.nonneg i) (hU i).le h1t ht0.le (by ring)
    rw [div_le_iff₀ ht0]
    linarith
  have hlim : Tendsto (fun t : ℝ ↦ simplexEmbed u i₀ * Real.log (t * simplexEmbed u i₀) + C)
      (𝓝[>] 0) atBot := by
    have hmul : Tendsto (fun t : ℝ ↦ t * simplexEmbed u i₀) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ ↦ t * simplexEmbed u i₀) :=
          continuous_id.mul continuous_const
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos ht (hU i₀)
    have hlog : Tendsto (fun t : ℝ ↦ Real.log (t * simplexEmbed u i₀)) (𝓝[>] 0) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp hmul
    have hscale : Tendsto (fun t : ℝ ↦ simplexEmbed u i₀ * Real.log (t * simplexEmbed u i₀))
        (𝓝[>] 0) atBot :=
      Filter.Tendsto.const_mul_atBot (hU i₀) hlog
    exact Filter.Tendsto.atBot_add hscale tendsto_const_nhds
  exact tendsto_atBot_mono' (𝓝[>] 0) hbound hlim

/-- The gradient of the reduced log-sum-exp function is the reduced softmax map. -/
theorem hasGradientAt_logSumExp {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt logSumExp (softmaxReduced u) u := by
  have hden : 0 < 1 + ∑ i : Fin m, Real.exp (u i) := one_add_sum_exp_pos u
  have hexp : ∀ i : Fin m,
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin m) ↦ Real.exp (v i))
        (Real.exp (u i) • EuclideanSpace.proj (𝕜 := ℝ) i) u := fun i ↦ by
    have h := (Real.hasDerivAt_exp (u i)).comp_hasFDerivAt u (hasFDerivAt_coord i u)
    exact h
  have hsum : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin m) ↦ 1 + ∑ i : Fin m, Real.exp (v i))
      (∑ i : Fin m, Real.exp (u i) • EuclideanSpace.proj (𝕜 := ℝ) i) u := by
    have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin m) ↦ (1 : ℝ)) 0 u :=
      hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) u
    have h2 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, Real.exp (v i))
        (∑ i : Fin m, Real.exp (u i) • EuclideanSpace.proj (𝕜 := ℝ) i) u :=
      HasFDerivAt.fun_sum fun i _ ↦ hexp i
    simpa only [zero_add] using h1.fun_add h2
  have htot : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin m) ↦
      Real.log (1 + ∑ i : Fin m, Real.exp (v i)))
      ((1 + ∑ i : Fin m, Real.exp (u i))⁻¹ •
        ∑ i : Fin m, Real.exp (u i) • EuclideanSpace.proj (𝕜 := ℝ) i) u := by
    have h := (Real.hasDerivAt_log hden.ne').comp_hasFDerivAt u hsum
    exact h
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : logSumExp = fun v : EuclideanSpace ℝ (Fin m) ↦
      Real.log (1 + ∑ i : Fin m, Real.exp (v i)) := by
    ext v; exact logSumExp_def v
  rw [hfun]
  refine htot.congr_fderiv (Eq.symm ?_)
  ext v
  have hproj : ∀ i : Fin m, EuclideanSpace.proj (𝕜 := ℝ) i v = v i := fun _ ↦ rfl
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, smul_apply, sum_apply, hproj, smul_eq_mul, softmaxReduced_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Legendre duality identity: on the open reduced simplex, the log-sum-exp evaluated at the
logit equals $\langle p, \sigma^{-1}(p) \rangle - \psi(p)$. -/
theorem legendreDual_negEntropyGen {m : ℕ} {p : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ interior (TauCeti.fullSimplex m)) :
    logSumExp (multiLogit p) = ⟪p, multiLogit p⟫_ℝ - negEntropyGen p := by
  rw [TauCeti.mem_interior_fullSimplex_iff] at hp
  have hlast : 0 < 1 - ∑ j : Fin m, p j := by linarith [hp.2]
  have hexp : ∀ j : Fin m, Real.exp (multiLogit p j) = p j / (1 - ∑ k : Fin m, p k) := fun j ↦ by
    rw [multiLogit_apply, Real.exp_log (div_pos (hp.1 j) hlast)]
  have hlhs : logSumExp (multiLogit p) = -Real.log (1 - ∑ k : Fin m, p k) := by
    rw [logSumExp_def]
    have hden : 1 + ∑ j : Fin m, Real.exp (multiLogit p j) = 1 / (1 - ∑ k : Fin m, p k) := by
      simp_rw [hexp, ← Finset.sum_div]
      field_simp [hlast.ne']
      ring
    rw [hden, one_div, Real.log_inv]
  rw [hlhs, negEntropyGen_eq_split, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, multiLogit_apply]
  have hterm : ∀ i : Fin m,
      Real.log (p i / (1 - ∑ j : Fin m, p j)) * p i =
        p i * Real.log (p i) - p i * Real.log (1 - ∑ j : Fin m, p j) := fun i ↦ by
    rw [Real.log_div (hp.1 i).ne' hlast.ne']
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

end NegEntropyGenerator

/-! ### Pinsker's Inequality and Sequential Consistency -/

section PinskerAndConsistency

private lemma log_sum_ineq_finset {c : ℕ} (S : Finset (Fin c)) {p q : Fin c → ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 < q i) :
    (∑ i ∈ S, p i) * Real.log ((∑ i ∈ S, p i) / (∑ i ∈ S, q i)) ≤
      ∑ i ∈ S, p i * Real.log (p i / q i) := by
  set P := ∑ i ∈ S, p i
  set Q := ∑ i ∈ S, q i
  have hP0 : 0 ≤ P := Finset.sum_nonneg hp
  rcases eq_or_lt_of_le hP0 with hPzero | hPpos
  · have hpi : ∀ i ∈ S, p i = 0 := fun i hi ↦
      (Finset.sum_eq_zero_iff_of_nonneg hp).mp hPzero.symm i hi
    have hsum0 : ∑ i ∈ S, p i * Real.log (p i / q i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hpi i hi, zero_mul]
    rw [← hPzero, zero_mul, hsum0]
  · have hSne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [P, h] at hPpos
    have hQpos : 0 < Q := Finset.sum_pos hq hSne
    have hpoint : ∀ i ∈ S,
        p i - (P / Q) * q i ≤ p i * Real.log (p i / q i) - p i * Real.log (P / Q) := fun i hi ↦ by
      rcases eq_or_lt_of_le (hp i hi) with hpi0 | hpipos
      · rw [← hpi0]
        simp only [zero_sub, zero_mul, sub_self, neg_nonpos]
        exact mul_nonneg (div_nonneg hPpos.le hQpos.le) (hq i hi).le
      · have hratio : 0 < (P * q i) / (Q * p i) :=
          div_pos (mul_pos hPpos (hq i hi)) (mul_pos hQpos hpipos)
        have hlog := Real.log_le_sub_one_of_pos hratio
        have hmul := mul_le_mul_of_nonneg_left hlog hpipos.le
        have hlog_eq : Real.log ((P * q i) / (Q * p i)) =
            Real.log (P / Q) - Real.log (p i / q i) := by
          rw [Real.log_div (mul_pos hPpos (hq i hi)).ne' (mul_pos hQpos hpipos).ne',
            Real.log_mul hPpos.ne' (hq i hi).ne',
            Real.log_mul hQpos.ne' hpipos.ne',
            Real.log_div hPpos.ne' hQpos.ne',
            Real.log_div hpipos.ne' (hq i hi).ne']
          ring
        have hrhs : p i * ((P * q i) / (Q * p i) - 1) = (P / Q) * q i - p i := by
          field_simp [hQpos.ne', hpipos.ne']
        rw [hlog_eq, hrhs] at hmul
        linarith
    have hsum_le := Finset.sum_le_sum hpoint
    have hleft : ∑ i ∈ S, (p i - (P / Q) * q i) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      change P - P / Q * Q = 0
      field_simp [hQpos.ne']
      ring
    have hright : ∑ i ∈ S, (p i * Real.log (p i / q i) - p i * Real.log (P / Q)) =
        (∑ i ∈ S, p i * Real.log (p i / q i)) - P * Real.log (P / Q) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hleft, hright] at hsum_le
    linarith

/-- Pinsker's inequality for multi-class KL divergence: $\|p - q\|_1^2 \le 2\,\mathrm{KL}(p\|q)$
for $p \in \overline{\Delta}^{c-1}$ and $q \in \Delta^{c-1}$. -/
theorem l1_sq_le_two_mul_discreteKLDiv {c : ℕ} {p q : Fin c → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : q ∈ Convexity.openSimplex (Fin c)) :
    (∑ i : Fin c, |p i - q i|) ^ 2 ≤ 2 * InformationTheory.discreteKLDiv p q := by
  rw [ProbabilityTheory.isProbDist_iff] at hp
  rw [Convexity.mem_openSimplex_iff] at hq
  let A : Finset (Fin c) := Finset.univ.filter (fun i ↦ q i ≤ p i)
  set P : ℝ := ∑ i ∈ A, p i
  set Q : ℝ := ∑ i ∈ A, q i
  have hPc : ∑ i ∈ Aᶜ, p i = 1 - P := by
    have h := Finset.sum_add_sum_compl A p
    linarith [hp.2]
  have hQc : ∑ i ∈ Aᶜ, q i = 1 - Q := by
    have h := Finset.sum_add_sum_compl A q
    linarith [hq.2]
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ ↦ hp.1 i
  have hP1 : P ≤ 1 := by
    have h : 0 ≤ ∑ i ∈ Aᶜ, p i := Finset.sum_nonneg fun i _ ↦ hp.1 i
    linarith
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ ↦ (hq.1 i).le
  have hQ1 : Q ≤ 1 := by
    have h : 0 ≤ ∑ i ∈ Aᶜ, q i := Finset.sum_nonneg fun i _ ↦ (hq.1 i).le
    linarith
  have hl1 : ∑ i : Fin c, |p i - q i| = 2 * (P - Q) := by
    rw [← Finset.sum_add_sum_compl A (fun i ↦ |p i - q i|)]
    have hA : ∑ i ∈ A, |p i - q i| = P - Q := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : q i ≤ p i := (Finset.mem_filter.mp hi).2
      exact abs_of_nonneg (sub_nonneg.mpr hle)
    have hAc : ∑ i ∈ Aᶜ, |p i - q i| = (1 - Q) - (1 - P) := by
      rw [← hQc, ← hPc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : p i < q i := by
        have hnot : ¬ (i ∈ A) := Finset.mem_compl.mp hi
        simpa [A] using hnot
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    rw [hA, hAc]
    ring
  have hkl_nonneg : 0 ≤ InformationTheory.discreteKLDiv p q :=
    InformationTheory.discreteKLDiv_nonneg hp.1 (fun i ↦ (hq.1 i).le) hp.2 hq.2
      (fun i hqi ↦ absurd hqi (hq.1 i).ne')
  by_cases hQzero : Q = 0
  · have hAempty : A = ∅ := by
      by_contra hne
      have hpos : 0 < Q :=
        Finset.sum_pos (fun i _ ↦ hq.1 i) (Finset.nonempty_iff_ne_empty.mpr hne)
      linarith
    have hPzero : P = 0 := by simp [P, hAempty]
    rw [hl1, hPzero, hQzero]
    linarith
  · by_cases hQone : Q = 1
    · have hAcempty : Aᶜ = ∅ := by
        by_contra hne
        have hpos : 0 < ∑ i ∈ Aᶜ, q i :=
          Finset.sum_pos (fun i _ ↦ hq.1 i) (Finset.nonempty_iff_ne_empty.mpr hne)
        linarith
      have hPone : P = 1 := by
        have h0 : ∑ i ∈ Aᶜ, p i = 0 := by simp [hAcempty]
        linarith
      rw [hl1, hPone, hQone]
      linarith
    · have hQpos : 0 < Q := lt_of_le_of_ne hQ0 (Ne.symm hQzero)
      have hQlt1 : Q < 1 := lt_of_le_of_ne hQ1 hQone
      have hdp : P * Real.log (P / Q) + (1 - P) * Real.log ((1 - P) / (1 - Q)) ≤
          InformationTheory.discreteKLDiv p q := by
        rw [InformationTheory.discreteKLDiv_eq_sum,
          ← Finset.sum_add_sum_compl A (fun i ↦ p i * Real.log (p i / q i))]
        have h1 := log_sum_ineq_finset A (fun i _ ↦ hp.1 i) (fun i _ ↦ hq.1 i)
        have h2 := log_sum_ineq_finset Aᶜ (fun i _ ↦ hp.1 i) (fun i _ ↦ hq.1 i)
        rw [hPc, hQc] at h2
        linarith
      have hbin : 2 * (P - Q) ^ 2 ≤
          P * Real.log (P / Q) + (1 - P) * Real.log ((1 - P) / (1 - Q)) := by
        rw [← InformationTheory.binaryKLDiv_def]
        exact InformationTheory.two_mul_sq_sub_le_binaryKLDiv hP0 hP1 hQpos hQlt1
      rw [hl1]
      nlinarith

/-- Squared Euclidean distance on the reduced simplex is controlled by twice the Bregman
divergence of negative Shannon entropy. -/
theorem norm_sq_le_two_mul_bregmanDivergence_negEntropyGen {m : ℕ}
    {p q : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ TauCeti.fullSimplex m) (hq : q ∈ interior (TauCeti.fullSimplex m)) :
    ‖p - q‖ ^ 2 ≤ 2 * bregmanDivergence negEntropyGen p q := by
  rw [bregmanDivergence_negEntropyGen_eq_discreteKLDiv hp hq]
  have hnorm_sq : ‖p - q‖ ^ 2 = ∑ i : Fin m, |p i - q i| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs]
  have hsq_le : ∑ i : Fin m, |p i - q i| ^ 2 ≤ (∑ i : Fin m, |p i - q i|) ^ 2 := by
    refine Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
  have hl1_le : ∑ i : Fin m, |p i - q i| ≤
      ∑ i : Fin (m + 1), |simplexEmbed p i - simplexEmbed q i| := by
    rw [Fin.sum_univ_castSucc]
    simp only [simplexEmbed_castSucc]
    linarith [abs_nonneg (simplexEmbed p (Fin.last m) - simplexEmbed q (Fin.last m))]
  have hsq_mono : (∑ i : Fin m, |p i - q i|) ^ 2 ≤
      (∑ i : Fin (m + 1), |simplexEmbed p i - simplexEmbed q i|) ^ 2 := by
    have hnonneg : 0 ≤ ∑ i : Fin m, |p i - q i| :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    nlinarith
  have hpinsker := l1_sq_le_two_mul_discreteKLDiv (isProbDist_simplexEmbed hp)
    (simplexEmbed_mem_openSimplex hq)
  linarith

/-- Sequential consistency of negative Shannon entropy on the open reduced simplex: if
$D_\psi(x_k, q) \to 0$, then $x_k \to q$. -/
theorem tendsto_of_bregmanDivergence_negEntropyGen_tendsto_zero {m : ℕ}
    {q : EuclideanSpace ℝ (Fin m)} {x : ℕ → EuclideanSpace ℝ (Fin m)}
    (hq : q ∈ interior (TauCeti.fullSimplex m))
    (hx : ∀ k, x k ∈ interior (TauCeti.fullSimplex m))
    (hlim : Tendsto (fun k ↦ bregmanDivergence negEntropyGen (x k) q) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 q) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun k ↦ ‖x k - q‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k ↦ 2 * bregmanDivergence negEntropyGen (x k) q)
      (fun k ↦ sq_nonneg _) (fun k ↦ ?_) ?_
    · exact norm_sq_le_two_mul_bregmanDivergence_negEntropyGen (interior_subset (hx k)) hq
    · simpa using hlim.const_mul 2
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖x k - q‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end PinskerAndConsistency

/-! ### Log-Ratio Bound from Multi-Class KL Divergence -/

section LogRatioBound

private lemma abs_log_sub_le_div_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a - b| / min a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
    rw [abs_of_nonpos (sub_nonpos.mpr hlog_le), neg_sub, ← Real.log_div hb.ne' ha.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    have heq : b / a - 1 = (b - a) / a := by field_simp [ha.ne']
    linarith
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    have hlog_le : Real.log b ≤ Real.log a := Real.log_le_log hb hba
    rw [abs_of_nonneg (sub_nonneg.mpr hlog_le), ← Real.log_div ha.ne' hb.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have heq : a / b - 1 = (a - b) / b := by field_simp [hb.ne']
    linarith

/-- Coordinatewise log-ratio bound from multi-class KL divergence via Pinsker's inequality. -/
theorem abs_log_sub_le_of_discreteKLDiv {c : ℕ} [NeZero c] {p q : Fin c → ℝ}
    (hp : p ∈ Convexity.openSimplex (Fin c)) (hq : q ∈ Convexity.openSimplex (Fin c))
    (i : Fin c) :
    |Real.log (p i) - Real.log (q i)| ≤
      Real.sqrt (2 * InformationTheory.discreteKLDiv p q) /
        (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ min (p j) (q j))) := by
  have hp' := Convexity.mem_openSimplex_iff.mp hp
  have hq' := Convexity.mem_openSimplex_iff.mp hq
  set mval := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ min (p j) (q j))
  have hm_pos : 0 < mval := by
    rw [Finset.lt_inf'_iff]
    intro j _
    exact lt_min (hp'.1 j) (hq'.1 j)
  have hm_le : mval ≤ min (p i) (q i) :=
    Finset.inf'_le (fun j ↦ min (p j) (q j)) (Finset.mem_univ i)
  have h1 : |Real.log (p i) - Real.log (q i)| ≤ |p i - q i| / min (p i) (q i) :=
    abs_log_sub_le_div_min (hp'.1 i) (hq'.1 i)
  have h2 : |p i - q i| ≤ ∑ j : Fin c, |p j - q j| :=
    Finset.single_le_sum (f := fun j ↦ |p j - q j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have h3 : ∑ j : Fin c, |p j - q j| ≤ Real.sqrt (2 * InformationTheory.discreteKLDiv p q) := by
    have hsq :=
      l1_sq_le_two_mul_discreteKLDiv (Convexity.openSimplex_iff_isProbDist_pos.mp hp).1 hq
    exact Real.le_sqrt_of_sq_le hsq
  calc |Real.log (p i) - Real.log (q i)|
      ≤ |p i - q i| / min (p i) (q i) := h1
    _ ≤ |p i - q i| / mval := div_le_div_of_nonneg_left (abs_nonneg _) hm_pos hm_le
    _ ≤ Real.sqrt (2 * InformationTheory.discreteKLDiv p q) / mval :=
        div_le_div_of_nonneg_right (h2.trans h3) hm_pos.le

/-- Uniform ($\ell_\infty$) log-ratio bound from multi-class KL divergence. -/
theorem sup_abs_log_sub_le_of_discreteKLDiv {c : ℕ} [NeZero c] {p q : Fin c → ℝ}
    (hp : p ∈ Convexity.openSimplex (Fin c)) (hq : q ∈ Convexity.openSimplex (Fin c)) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin c ↦ |Real.log (p i) - Real.log (q i)|) ≤
      Real.sqrt (2 * InformationTheory.discreteKLDiv p q) /
        (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ min (p j) (q j))) :=
  Finset.sup'_le _ _ fun i _ ↦ abs_log_sub_le_of_discreteKLDiv hp hq i

end LogRatioBound

/-! ### Coordinate-Chart Independence on the Probability Simplex -/

section CoordinateIndependence

/-- Chart projection dropping coordinate $k$ from a $(m+1)$-dimensional vector. -/
def dropCoord {m : ℕ} (k : Fin (m + 1)) (p : Fin (m + 1) → ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ p (k.succAbove i))

theorem dropCoord_def {m : ℕ} (k : Fin (m + 1)) (p : Fin (m + 1) → ℝ) :
    dropCoord k p = WithLp.toLp 2 (fun i : Fin m ↦ p (k.succAbove i)) := by
  rfl

@[simp]
theorem dropCoord_apply {m : ℕ} (k : Fin (m + 1)) (p : Fin (m + 1) → ℝ) (i : Fin m) :
    dropCoord k p i = p (k.succAbove i) := by
  rfl

/-- Inverse chart embedding $\mathbb{R}^m \to \mathbb{R}^{m+1}$ inserting $1 - \sum_i v_i$ at
coordinate $k$. -/
def embedCoord {m : ℕ} (k : Fin (m + 1)) (v : EuclideanSpace ℝ (Fin m)) :
    Fin (m + 1) → ℝ :=
  k.insertNth (1 - ∑ i : Fin m, v i) (fun i ↦ v i)

theorem embedCoord_def {m : ℕ} (k : Fin (m + 1)) (v : EuclideanSpace ℝ (Fin m)) :
    embedCoord k v = k.insertNth (1 - ∑ i : Fin m, v i) (fun i ↦ v i) := by
  rfl

@[simp]
theorem embedCoord_same {m : ℕ} (k : Fin (m + 1)) (v : EuclideanSpace ℝ (Fin m)) :
    embedCoord k v k = 1 - ∑ i : Fin m, v i := by
  simp [embedCoord]

@[simp]
theorem embedCoord_succAbove {m : ℕ} (k : Fin (m + 1)) (v : EuclideanSpace ℝ (Fin m))
    (i : Fin m) :
    embedCoord k v (k.succAbove i) = v i := by
  simp [embedCoord]

theorem sum_embedCoord {m : ℕ} (k : Fin (m + 1)) (v : EuclideanSpace ℝ (Fin m)) :
    ∑ j : Fin (m + 1), embedCoord k v j = 1 := by
  rw [Fin.sum_univ_succAbove _ k]
  simp

@[simp]
theorem dropCoord_embedCoord {m : ℕ} (k : Fin (m + 1)) (v : EuclideanSpace ℝ (Fin m)) :
    dropCoord k (embedCoord k v) = v := by
  ext i
  simp

theorem embedCoord_dropCoord {m : ℕ} (k : Fin (m + 1)) {p : Fin (m + 1) → ℝ}
    (hsum : ∑ j : Fin (m + 1), p j = 1) :
    embedCoord k (dropCoord k p) = p := by
  ext j
  refine Fin.succAboveCases k ?_ (fun i ↦ ?_) j
  · rw [embedCoord_same]
    have h := Fin.sum_univ_succAbove p k
    simp only [dropCoord_apply]
    linarith
  · rw [embedCoord_succAbove, dropCoord_apply]

theorem dropCoord_mem_interior_fullSimplex {m : ℕ} (k : Fin (m + 1)) {p : Fin (m + 1) → ℝ}
    (hp : p ∈ Convexity.openSimplex (Fin (m + 1))) :
    dropCoord k p ∈ interior (TauCeti.fullSimplex m) := by
  rw [Convexity.mem_openSimplex_iff] at hp
  rw [TauCeti.mem_interior_fullSimplex_iff]
  refine ⟨fun i ↦ hp.1 (k.succAbove i), ?_⟩
  have h := Fin.sum_univ_succAbove p k
  simp only [dropCoord_apply]
  linarith [hp.1 k, hp.2]

theorem dropCoord_mem_fullSimplex {m : ℕ} (k : Fin (m + 1)) {p : Fin (m + 1) → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    dropCoord k p ∈ TauCeti.fullSimplex m := by
  rw [ProbabilityTheory.isProbDist_iff] at hp
  rw [TauCeti.mem_fullSimplex_iff]
  refine ⟨fun i ↦ hp.1 (k.succAbove i), ?_⟩
  have h := Fin.sum_univ_succAbove p k
  simp only [dropCoord_apply]
  linarith [hp.1 k, hp.2]

private lemma embedCoord_add_sub {m : ℕ} (k : Fin (m + 1))
    (u v : EuclideanSpace ℝ (Fin m)) (j : Fin (m + 1)) :
    embedCoord k (u + v) j = embedCoord k u j + embedCoord k v j - embedCoord k 0 j := by
  refine Fin.succAboveCases k ?_ (fun i ↦ ?_) j
  · simp only [embedCoord_same, PiLp.add_apply, PiLp.zero_apply, Finset.sum_add_distrib,
      Finset.sum_const_zero, sub_zero]
    ring
  · simp only [embedCoord_succAbove, PiLp.add_apply, PiLp.zero_apply, sub_zero]

private lemma embedCoord_smul_sub {m : ℕ} (k : Fin (m + 1))
    (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) (j : Fin (m + 1)) :
    embedCoord k (r • u) j - embedCoord k 0 j = r * (embedCoord k u j - embedCoord k 0 j) := by
  refine Fin.succAboveCases k ?_ (fun i ↦ ?_) j
  · simp only [embedCoord_same, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      ← Finset.mul_sum, Finset.sum_const_zero, sub_zero]
    ring
  · simp only [embedCoord_succAbove, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, sub_zero]

/-- Every transition map `dropCoord k₂ ∘ embedCoord k₁` between simplex coordinate charts is
affine on $\mathbb{R}^m$. -/
theorem dropCoord_comp_embedCoord_affine {m : ℕ} (k₁ k₂ : Fin (m + 1)) :
    ∃ A : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ v : EuclideanSpace ℝ (Fin m), A v = dropCoord k₂ (embedCoord k₁ v) := by
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun v ↦ dropCoord k₂ (embedCoord k₁ v) - dropCoord k₂ (embedCoord k₁ 0)
      map_add' := fun u v ↦ by
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, dropCoord_apply,
          embedCoord_add_sub k₁ u v (k₂.succAbove i)]
        ring
      map_smul' := fun r u ↦ by
        ext i
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, dropCoord_apply, RingHom.id_apply,
          embedCoord_smul_sub k₁ r u (k₂.succAbove i)] }
  refine ⟨AffineMap.mk' (fun v ↦ dropCoord k₂ (embedCoord k₁ v)) L 0 (fun v ↦ ?_), fun _ ↦ rfl⟩
  simp [L]

private lemma negEntropyGenCoord_eq {m : ℕ} (k : Fin (m + 1))
    (w : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin (m + 1), embedCoord k w i * Real.log (embedCoord k w i)) = negEntropyGen w := by
  rw [Fin.sum_univ_succAbove _ k, negEntropyGen_eq_split]
  simp only [embedCoord_same, embedCoord_succAbove]
  ring

private lemma discreteKLDiv_embedCoord_eq {m : ℕ} (k : Fin (m + 1))
    (u v : EuclideanSpace ℝ (Fin m)) :
    InformationTheory.discreteKLDiv (embedCoord k u) (embedCoord k v) =
      InformationTheory.discreteKLDiv (simplexEmbed u) (simplexEmbed v) := by
  rw [InformationTheory.discreteKLDiv_eq_sum, InformationTheory.discreteKLDiv_eq_sum,
    Fin.sum_univ_succAbove _ k, Fin.sum_univ_castSucc]
  simp only [embedCoord_same, embedCoord_succAbove, simplexEmbed_last, simplexEmbed_castSucc]
  ring

/-- The Bregman divergence of negative Shannon entropy in chart `k` coincides with multi-class
KL divergence, independently of the dropped coordinate `k`. -/
theorem bregmanDivergence_coord_invariant {m : ℕ} (k : Fin (m + 1))
    {u v : EuclideanSpace ℝ (Fin m)}
    (hu : u ∈ TauCeti.fullSimplex m) (hv : v ∈ interior (TauCeti.fullSimplex m)) :
    bregmanDivergence
      (fun w ↦ ∑ i : Fin (m + 1), embedCoord k w i * Real.log (embedCoord k w i)) u v =
        InformationTheory.discreteKLDiv (embedCoord k u) (embedCoord k v) := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin m) ↦
      ∑ i : Fin (m + 1), embedCoord k w i * Real.log (embedCoord k w i)) = negEntropyGen := by
    ext w
    exact negEntropyGenCoord_eq k w
  rw [hfun, discreteKLDiv_embedCoord_eq k u v]
  exact bregmanDivergence_negEntropyGen_eq_discreteKLDiv hu hv

/-- For fixed distributions $p \in \overline{\Delta}^m$ and $q \in \Delta^m$, evaluating the
chart-level Bregman divergence on `(dropCoord k p, dropCoord k q)` yields `discreteKLDiv p q` for
every choice of dropped coordinate `k`. -/
theorem bregmanDivergence_dropCoord_eq_discreteKLDiv {m : ℕ} (k : Fin (m + 1))
    {p q : Fin (m + 1) → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : q ∈ Convexity.openSimplex (Fin (m + 1))) :
    bregmanDivergence
      (fun w ↦ ∑ i : Fin (m + 1), embedCoord k w i * Real.log (embedCoord k w i))
      (dropCoord k p) (dropCoord k q) = InformationTheory.discreteKLDiv p q := by
  rw [bregmanDivergence_coord_invariant k (dropCoord_mem_fullSimplex k hp)
    (dropCoord_mem_interior_fullSimplex k hq),
    embedCoord_dropCoord k hp.sum_eq_one,
    embedCoord_dropCoord k (Convexity.mem_openSimplex_iff.mp hq).2]

end CoordinateIndependence

end Papers.arxiv_2501_19105

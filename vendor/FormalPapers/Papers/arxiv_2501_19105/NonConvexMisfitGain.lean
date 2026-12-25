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
public import Papers.arxiv_2501_19105.BregmanGeometry
public import Papers.arxiv_2501_19105.MultiClassKL
public import Papers.arxiv_2501_19105.JensenGap

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Topology

/-!
# Non-Convex Misfit-Gain Inequalities for Multi-Class and Binary Cross-Entropy

Formalization of the non-convex weak-to-strong generalization misfit-gain theorems for
$k$-convex hulls of regularized predictor classes under multi-class and binary cross-entropy
loss, proved under standard Lean axioms.

## Main Results

- `multiClass_misfit_gain_nonconvex_explicit`: Explicit finite-$k$, finite-$\varepsilon$
  multi-class misfit-gain bound obtained via forward Bregman projection onto the closed convex
  hull, the functional Jensen approximation gap bound, the uniform log-ratio bound, and
  Cauchy–Schwarz.
- `multiClass_misfit_gain_nonconvex`: Multi-class non-convex misfit-gain inequality with
  $O(\sqrt{c / k})$ approximation error.
- `binary_misfit_gain_nonconvex`: Binary non-convex misfit-gain inequality with
  $O(1 / \sqrt{k})$ approximation error, obtained as the $c = 2$ specialization.
- `nonvacuity_binary_nonconvex_witness` and `nonvacuity_multiClass_nonconvex_witness`:
  Non-degenerate non-convex finite-support witnesses jointly satisfying all hypotheses of the
  binary and three-class non-convex theorems.
-/

public section

open Filter Set Topology
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2501_19105

/-! ### Auxiliary Geometric and Analytic Lemmas -/

section Helpers

private lemma convex_pi_interior_fullSimplex_set {X : Type*} (m : ℕ) :
    Convex ℝ {u : X → EuclideanSpace ℝ (Fin m) | ∀ x, u x ∈ interior (TauCeti.fullSimplex m)} :=
  fun _ hu _ hv _ _ ha hb hab x ↦ (TauCeti.convex_fullSimplex m).interior (hu x) (hv x) ha hb hab

private lemma isClosed_pi_fullSimplex {X : Type*} (m : ℕ) :
    IsClosed {u : X → EuclideanSpace ℝ (Fin m) | ∀ x, u x ∈ TauCeti.fullSimplex m} := by
  have heq : {u : X → EuclideanSpace ℝ (Fin m) | ∀ x, u x ∈ TauCeti.fullSimplex m} =
      ⋂ x : X, (fun u : X → EuclideanSpace ℝ (Fin m) ↦ u x) ⁻¹' TauCeti.fullSimplex m := by
    ext u; simp
  rw [heq]
  exact isClosed_iInter fun x ↦ (TauCeti.isClosed_fullSimplex m).preimage (continuous_apply x)

private lemma simplexEmbed_add_smul {m : ℕ} (p q : EuclideanSpace ℝ (Fin m))
    {a b : ℝ} (hab : a + b = 1) (i : Fin (m + 1)) :
    simplexEmbed (a • p + b • q) i = a * simplexEmbed p i + b * simplexEmbed q i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [simplexEmbed_last, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : 1 = a + b := hab.symm
    linarith
  · simp only [simplexEmbed_castSucc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma continuous_simplexEmbed_coord {X : Type*} {m : ℕ} (x : X) (i : Fin (m + 1)) :
    Continuous (fun u : X → EuclideanSpace ℝ (Fin m) ↦ simplexEmbed (u x) i) := by
  have hcoord : ∀ j : Fin m, Continuous (fun u : X → EuclideanSpace ℝ (Fin m) ↦ u x j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (continuous_apply x)
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have heq : (fun u : X → EuclideanSpace ℝ (Fin m) ↦ simplexEmbed (u x) (Fin.last m)) =
        fun u ↦ 1 - ∑ j : Fin m, u x j := by
      ext u; exact simplexEmbed_last (u x)
    rw [heq]
    fun_prop
  · have heq : (fun u : X → EuclideanSpace ℝ (Fin m) ↦ simplexEmbed (u x) j.castSucc) =
        fun u ↦ u x j := by
      ext u; exact simplexEmbed_castSucc (u x) j
    rw [heq]
    exact hcoord j

private lemma expBregman_negEntropyGen_eq_expDiscreteKLDiv {X : Type*} [Fintype X] {m : ℕ}
    (P : PMF X) {u v : X → EuclideanSpace ℝ (Fin m)}
    (hu : ∀ x, u x ∈ TauCeti.fullSimplex m) (hv : ∀ x, v x ∈ interior (TauCeti.fullSimplex m)) :
    expBregman P negEntropyGen u v =
      expPMF P (fun x ↦
        InformationTheory.discreteKLDiv (simplexEmbed (u x)) (simplexEmbed (v x))) := by
  rw [expBregman_apply]
  congr 1
  ext x
  exact bregmanDivergence_negEntropyGen_eq_discreteKLDiv (hu x) (hv x)

private lemma discreteKLDiv_sub_discreteKLDiv_abs_le {c : ℕ} [NeZero c] {p q r : Fin c → ℝ}
    (hp : p ∈ Convexity.openSimplex (Fin c)) (hq : q ∈ Convexity.openSimplex (Fin c))
    (hr : r ∈ Convexity.openSimplex (Fin c)) :
    |InformationTheory.discreteKLDiv p q - InformationTheory.discreteKLDiv p r| ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin c ↦ |Real.log (r i) - Real.log (q i)|) := by
  have hp' := Convexity.mem_openSimplex_iff.mp hp
  have hq' := Convexity.mem_openSimplex_iff.mp hq
  have hr' := Convexity.mem_openSimplex_iff.mp hr
  have hdiff :
      InformationTheory.discreteKLDiv p q - InformationTheory.discreteKLDiv p r =
        ∑ i : Fin c, p i * (Real.log (r i) - Real.log (q i)) := by
    rw [InformationTheory.discreteKLDiv_eq_sum, InformationTheory.discreteKLDiv_eq_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_div (hp'.1 i).ne' (hq'.1 i).ne', Real.log_div (hp'.1 i).ne' (hr'.1 i).ne']
    ring
  rw [hdiff]
  set S : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin c ↦ |Real.log (r i) - Real.log (q i)|)
  calc |∑ i : Fin c, p i * (Real.log (r i) - Real.log (q i))|
      ≤ ∑ i : Fin c, |p i * (Real.log (r i) - Real.log (q i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin c, p i * |Real.log (r i) - Real.log (q i)| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_pos (hp'.1 i)]
    _ ≤ ∑ i : Fin c, p i * S :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j : Fin c ↦ |Real.log (r j) - Real.log (q j)|) (Finset.mem_univ i))
          (hp'.1 i).le
    _ = S := by rw [← Finset.sum_mul, hp'.2, one_mul]

private lemma expPMF_mul_sqrt_le {X : Type*} [Fintype X] (P : PMF X) {a b : X → ℝ}
    (hb : ∀ x, 0 ≤ b x) :
    expPMF P (fun x ↦ a x * Real.sqrt (b x)) ≤
      Real.sqrt (expPMF P (fun x ↦ (a x) ^ 2)) * Real.sqrt (expPMF P b) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
    (fun x ↦ Real.sqrt (P x).toReal * a x)
    (fun x ↦ Real.sqrt (P x).toReal * Real.sqrt (b x))
  have hlhs :
      ∑ x : X, (Real.sqrt (P x).toReal * a x) * (Real.sqrt (P x).toReal * Real.sqrt (b x)) =
        expPMF P (fun x ↦ a x * Real.sqrt (b x)) := by
    rw [expPMF_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsq : Real.sqrt (P x).toReal * Real.sqrt (P x).toReal = (P x).toReal :=
      Real.mul_self_sqrt ENNReal.toReal_nonneg
    calc (Real.sqrt (P x).toReal * a x) * (Real.sqrt (P x).toReal * Real.sqrt (b x))
        = (Real.sqrt (P x).toReal * Real.sqrt (P x).toReal) * (a x * Real.sqrt (b x)) := by ring
      _ = (P x).toReal * (a x * Real.sqrt (b x)) := by rw [hsq]
  have hrhs1 :
      ∑ x : X, (Real.sqrt (P x).toReal * a x) ^ 2 = expPMF P (fun x ↦ (a x) ^ 2) := by
    rw [expPMF_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hrhs2 :
      ∑ x : X, (Real.sqrt (P x).toReal * Real.sqrt (b x)) ^ 2 = expPMF P b := by
    rw [expPMF_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (hb x)]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hle := Real.le_sqrt_of_sq_le hcs
  rw [Real.sqrt_mul (expPMF_nonneg P fun x ↦ sq_nonneg (a x))] at hle
  exact hle

end Helpers

/-! ### 1. Multi-Class Non-Convex Misfit-Gain Theorems -/

section MultiClassNonConvex

/-- Explicit non-convex multi-class misfit-gain inequality for near-optimal predictors in the
$k$-convex hull $\mathrm{co}^k \mathcal{F}$ of a regularized predictor class $\mathcal{F}$ on a
finite support. -/
theorem multiClass_misfit_gain_nonconvex_explicit {X : Type*} [Fintype X]
    (P : PMF X) (hP : ∀ x, P x ≠ 0) {m d_s d_w : ℕ}
    {h_s : X → EuclideanSpace ℝ (Fin d_s)} {h_w : X → EuclideanSpace ℝ (Fin d_w)}
    {f_w : EuclideanSpace ℝ (Fin d_w) → EuclideanSpace ℝ (Fin m)}
    (hf_w : ∀ v, f_w v ∈ interior (TauCeti.fullSimplex m))
    {g : X → EuclideanSpace ℝ (Fin m)} (hg : ∀ x, g x ∈ interior (TauCeti.fullSimplex m))
    {F : Set (EuclideanSpace ℝ (Fin d_s) → EuclideanSpace ℝ (Fin m))}
    (hF_mem : ∀ f ∈ F, ∀ v, f v ∈ interior (TauCeti.fullSimplex m))
    (hreal : ∃ f_star ∈ F, g = f_star ∘ h_s)
    (hreg : ∀ x : X, ∀ i : Fin (m + 1),
      BddAbove {r : ℝ | ∃ f ∈ F, r = (simplexEmbed (f (h_s x)) i)⁻¹})
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    {f_s : EuclideanSpace ℝ (Fin d_s) → EuclideanSpace ℝ (Fin m)}
    (hf_s : f_s ∈ kConvexHull k F)
    (hf_s_opt :
      expPMF P (fun x ↦ InformationTheory.discreteKLDiv
          (simplexEmbed (f_s (h_s x))) (simplexEmbed (f_w (h_w x)))) ≤
        sInf {r : ℝ | ∃ f ∈ kConvexHull k F,
          r = expPMF P (fun x ↦ InformationTheory.discreteKLDiv
            (simplexEmbed (f (h_s x))) (simplexEmbed (f_w (h_w x))))} + ε) :
    let M_x : X → Fin (m + 1) → ℝ :=
      fun x i ↦ sSup {r : ℝ | ∃ f ∈ F, r = (simplexEmbed (f (h_s x)) i)⁻¹}
    let ρ : Fin (m + 1) → ℝ := fun i ↦ expPMF P (fun x ↦ M_x x i)
    let M_max : X → ℝ :=
      fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ M_x x i)
    expPMF P (fun x ↦ multiCrossEntropy (simplexEmbed (g x)) (simplexEmbed (f_s (h_s x)))) ≤
      expPMF P (fun x ↦ multiCrossEntropy (simplexEmbed (g x)) (simplexEmbed (f_w (h_w x)))) -
        expPMF P (fun x ↦ InformationTheory.discreteKLDiv
          (simplexEmbed (f_s (h_s x))) (simplexEmbed (f_w (h_w x)))) +
        ε + (1 / (8 * (k : ℝ))) * (∑ i : Fin (m + 1), ρ i) +
        Real.sqrt (expPMF P (fun x ↦ (M_max x) ^ 2)) *
          Real.sqrt ((1 / (4 * (k : ℝ))) * (∑ i : Fin (m + 1), ρ i) + 2 * ε) := by
  intro M_x ρ M_max
  let F_comp : Set (X → EuclideanSpace ℝ (Fin m)) := (fun f ↦ f ∘ h_s) '' F
  let W : Set (X → EuclideanSpace ℝ (Fin m)) := closure (convexHull ℝ F_comp)
  obtain ⟨f_star, hf_star, hg_eq⟩ := hreal
  have hg_Fcomp : g ∈ F_comp := ⟨f_star, hf_star, hg_eq.symm⟩
  have hF_comp_ne : F_comp.Nonempty := ⟨g, hg_Fcomp⟩
  have hF_comp_mem : ∀ u ∈ F_comp, ∀ x, u x ∈ interior (TauCeti.fullSimplex m) := by
    rintro _ ⟨f, hf, rfl⟩ x
    exact hF_mem f hf (h_s x)
  have hconv_sub : convexHull ℝ F_comp ⊆ {u | ∀ x, u x ∈ interior (TauCeti.fullSimplex m)} :=
    convexHull_min hF_comp_mem (convex_pi_interior_fullSimplex_set m)
  have hW_sub_closed : W ⊆ {u | ∀ x, u x ∈ TauCeti.fullSimplex m} :=
    closure_minimal (fun u hu x ↦ interior_subset (hconv_sub hu x)) (isClosed_pi_fullSimplex m)
  have hW_sub_cl : W ⊆ {u | ∀ x, u x ∈ closure (interior (TauCeti.fullSimplex m))} := by
    simpa only [TauCeti.closure_interior_fullSimplex] using hW_sub_closed
  have hW_closed : IsClosed W := isClosed_closure
  have hW_conv : Convex ℝ W := (convex_convexHull ℝ F_comp).closure
  have hg_W : g ∈ W := subset_closure (subset_convexHull ℝ F_comp hg_Fcomp)
  have hWU_ne : (W ∩ {u | ∀ x, u x ∈ interior (TauCeti.fullSimplex m)}).Nonempty := ⟨g, hg_W, hg⟩
  have hconv_cl : ConvexOn ℝ (closure (interior (TauCeti.fullSimplex m))) negEntropyGen := by
    rw [TauCeti.closure_interior_fullSimplex]; exact convexOn_negEntropyGen_closure m
  have hcont_cl : ContinuousOn negEntropyGen (closure (interior (TauCeti.fullSimplex m))) := by
    rw [TauCeti.closure_interior_fullSimplex]; exact continuousOn_negEntropyGen_closure m
  have hsteep : IsBoundarySteep negEntropyGen (interior (TauCeti.fullSimplex m)) :=
    isBoundarySteep_iff.mpr fun _ hb _ hu ↦ negEntropyGen_steep hb hu
  obtain ⟨g_proj, ⟨hg_proj_mem, hg_proj_isProj⟩, _⟩ :=
    existsUnique_expBregmanProjection_of_steep P hP isOpen_interior
      (TauCeti.convex_fullSimplex m).interior (strictConvexOn_negEntropyGen m) hconv_cl hcont_cl
      (contDiffOn_negEntropyGen m) hsteep hW_sub_cl hWU_ne hW_closed hW_conv
      (z := f_w ∘ h_w) (fun x ↦ hf_w (h_w x))
  have hg_proj_W : g_proj ∈ W := (isExpBregmanProjection_iff.mp hg_proj_isProj).1
  have hMx_pos : ∀ x i, 0 < M_x x i := fun x i ↦ by
    have hpos : 0 < (simplexEmbed (f_star (h_s x)) i)⁻¹ :=
      inv_pos.mpr
        ((Convexity.mem_openSimplex_iff.mp
          (simplexEmbed_mem_openSimplex (hF_mem f_star hf_star (h_s x)))).1 i)
    exact lt_of_lt_of_le hpos (le_csSup (hreg x i) ⟨f_star, hf_star, rfl⟩)
  have hW_lower : ∀ u ∈ W, ∀ x i, (M_x x i)⁻¹ ≤ simplexEmbed (u x) i := by
    let L : Set (X → EuclideanSpace ℝ (Fin m)) :=
      {u | ∀ x i, (M_x x i)⁻¹ ≤ simplexEmbed (u x) i}
    have hFL : F_comp ⊆ L := by
      rintro _ ⟨f, hf, rfl⟩ x i
      have hpos : 0 < simplexEmbed (f (h_s x)) i :=
        (Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex (hF_mem f hf (h_s x)))).1 i
      have hle : (simplexEmbed (f (h_s x)) i)⁻¹ ≤ M_x x i := le_csSup (hreg x i) ⟨f, hf, rfl⟩
      simpa using inv_anti₀ (inv_pos.mpr hpos) hle
    have hL_conv : Convex ℝ L := by
      intro u hu v hv a b ha hb hab x i
      change (M_x x i)⁻¹ ≤ simplexEmbed (a • u x + b • v x) i
      rw [simplexEmbed_add_smul (u x) (v x) hab i]
      have h1 : a * (M_x x i)⁻¹ ≤ a * simplexEmbed (u x) i :=
        mul_le_mul_of_nonneg_left (hu x i) ha
      have h2 : b * (M_x x i)⁻¹ ≤ b * simplexEmbed (v x) i :=
        mul_le_mul_of_nonneg_left (hv x i) hb
      have hsum : a * (M_x x i)⁻¹ + b * (M_x x i)⁻¹ = (M_x x i)⁻¹ := by
        rw [← add_mul, hab, one_mul]
      linarith
    have hL_closed : IsClosed L := by
      have heq : L = ⋂ x : X, ⋂ i : Fin (m + 1),
          {u : X → EuclideanSpace ℝ (Fin m) | (M_x x i)⁻¹ ≤ simplexEmbed (u x) i} := by
        ext u; simp [L]
      rw [heq]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun i ↦
        isClosed_le continuous_const (continuous_simplexEmbed_coord x i)
    exact closure_minimal (convexHull_min hFL hL_conv) hL_closed
  have hf_s_comp_kconv : f_s ∘ h_s ∈ kConvexHull k F_comp := by
    rw [← kConvexHull_comp]
    exact ⟨f_s, hf_s, rfl⟩
  have hf_s_comp_conv : f_s ∘ h_s ∈ convexHull ℝ F_comp :=
    kConvexHull_subset_convexHull k F_comp hf_s_comp_kconv
  have hf_s_comp_W : f_s ∘ h_s ∈ W := subset_closure hf_s_comp_conv
  have hf_s_mem : ∀ x, f_s (h_s x) ∈ interior (TauCeti.fullSimplex m) := hconv_sub hf_s_comp_conv
  let S_inf : Set ℝ :=
    {r : ℝ | ∃ f ∈ kConvexHull k F,
      r = expPMF P (fun x ↦ InformationTheory.discreteKLDiv
        (simplexEmbed (f (h_s x))) (simplexEmbed (f_w (h_w x))))}
  have hS_inf_bdd : BddBelow S_inf := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hf_comp : f ∘ h_s ∈ convexHull ℝ F_comp := by
      apply kConvexHull_subset_convexHull k F_comp
      rw [← kConvexHull_comp]
      exact ⟨f, hf, rfl⟩
    have hf_mem' : ∀ x, f (h_s x) ∈ interior (TauCeti.fullSimplex m) := hconv_sub hf_comp
    rw [← expBregman_negEntropyGen_eq_expDiscreteKLDiv P
      (fun x ↦ interior_subset (hf_mem' x)) (fun x ↦ hf_w (h_w x))]
    exact expBregman_nonneg P (TauCeti.convex_fullSimplex m).interior
      (strictConvexOn_negEntropyGen m).convexOn
      (fun u hu ↦ ((contDiffOn_negEntropyGen m).differentiableOn one_ne_zero u hu).differentiableAt
        (isOpen_interior.mem_nhds hu))
      hf_mem' (fun x ↦ hf_w (h_w x))
  have hset_eq : ∀ x i,
      {r : ℝ | ∃ u ∈ F_comp, r = (simplexEmbed (u x) i)⁻¹} =
        {r : ℝ | ∃ f ∈ F, r = (simplexEmbed (f (h_s x)) i)⁻¹} := fun x i ↦ by
    ext r
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩; exact ⟨f ∘ h_s, ⟨f, hf, rfl⟩, rfl⟩
  have hreg_comp : ∀ x i, BddAbove {r : ℝ | ∃ u ∈ F_comp, r = (simplexEmbed (u x) i)⁻¹} :=
    fun x i ↦ by rw [hset_eq x i]; exact hreg x i
  have hgap_bdd := jensenApproxGap_expNegEntropy_bddAbove hk P hF_comp_ne hF_comp_mem hreg_comp
  have hgap_le : jensenApproxGap k (convexHull ℝ F_comp) (expNegEntropy P) ≤
      (1 / (8 * (k : ℝ))) * ∑ i : Fin (m + 1), ρ i := by
    have h := jensen_gap_entropy_func hk P hF_comp_ne hF_comp_mem hreg_comp
    simpa only [hset_eq] using h
  let gap : ℝ := (1 / (8 * (k : ℝ))) * ∑ i : Fin (m + 1), ρ i
  have hinf_le_conv : ∀ y ∈ convexHull ℝ F_comp,
      sInf S_inf ≤ expBregman P negEntropyGen y (f_w ∘ h_w) + gap := fun y hy ↦ by
    obtain ⟨u, hu_kconv, hu_le⟩ :=
      exists_kConvexHull_expDiscreteKLDiv_le P hF_comp_mem (fun x ↦ hf_w (h_w x)) hy hk hgap_bdd
    rw [← kConvexHull_comp] at hu_kconv
    obtain ⟨f, hf_kconv, rfl⟩ := hu_kconv
    have hmem : expPMF P (fun x ↦ InformationTheory.discreteKLDiv (simplexEmbed (f (h_s x)))
        (simplexEmbed (f_w (h_w x)))) ∈ S_inf := ⟨f, hf_kconv, rfl⟩
    have hy_mem : ∀ x, y x ∈ interior (TauCeti.fullSimplex m) := hconv_sub hy
    have hby := expBregman_negEntropyGen_eq_expDiscreteKLDiv P (u := y) (v := f_w ∘ h_w)
      (fun x ↦ interior_subset (hy_mem x)) (fun x ↦ hf_w (h_w x))
    calc sInf S_inf
        ≤ expPMF P (fun x ↦ InformationTheory.discreteKLDiv
            (simplexEmbed (f (h_s x))) (simplexEmbed (f_w (h_w x)))) :=
          csInf_le hS_inf_bdd hmem
      _ ≤ expPMF P (fun x ↦ InformationTheory.discreteKLDiv
            (simplexEmbed (y x)) (simplexEmbed (f_w (h_w x)))) +
            jensenApproxGap k (convexHull ℝ F_comp) (expNegEntropy P) := hu_le
      _ ≤ expBregman P negEntropyGen y (f_w ∘ h_w) + gap := by
            rw [hby]; dsimp only [Function.comp_apply]; linarith
  have hinf_le_proj :
      sInf S_inf ≤ expBregman P negEntropyGen g_proj (f_w ∘ h_w) + gap := by
    have hcont_W : ContinuousOn (fun y ↦ expBregman P negEntropyGen y (f_w ∘ h_w)) W :=
      (continuousOn_expBregman_left P hcont_cl (f_w ∘ h_w)).mono hW_sub_cl
    have hclosed_sub :
        IsClosed (W ∩ (fun y ↦ expBregman P negEntropyGen y (f_w ∘ h_w)) ⁻¹'
          Set.Ici (sInf S_inf - gap)) :=
      hcont_W.preimage_isClosed_of_isClosed hW_closed isClosed_Ici
    have hsub_conv : convexHull ℝ F_comp ⊆
        W ∩ (fun y ↦ expBregman P negEntropyGen y (f_w ∘ h_w)) ⁻¹'
          Set.Ici (sInf S_inf - gap) := fun y hy ↦ by
      refine ⟨subset_closure hy, ?_⟩
      change sInf S_inf - gap ≤ expBregman P negEntropyGen y (f_w ∘ h_w)
      linarith [hinf_le_conv y hy]
    have hmem_proj := (closure_minimal hsub_conv hclosed_sub hg_proj_W).2
    change sInf S_inf - gap ≤ expBregman P negEntropyGen g_proj (f_w ∘ h_w) at hmem_proj
    linarith
  have hpyth := expBregman_pythagorean_ineq P isOpen_interior
    (contDiffOn_negEntropyGen m) hW_conv hg_proj_mem (z := f_w ∘ h_w)
    (fun x ↦ hf_w (h_w x)) hg_proj_isProj
  have hpyth_g := hpyth g hg_W
  have hpyth_fs := hpyth (f_s ∘ h_s) hf_s_comp_W
  have hbg_g_proj := expBregman_negEntropyGen_eq_expDiscreteKLDiv P (u := g) (v := g_proj)
    (fun x ↦ interior_subset (hg x)) hg_proj_mem
  have hbg_g_fw := expBregman_negEntropyGen_eq_expDiscreteKLDiv P (u := g) (v := f_w ∘ h_w)
    (fun x ↦ interior_subset (hg x)) (fun x ↦ hf_w (h_w x))
  have hbg_proj_fw := expBregman_negEntropyGen_eq_expDiscreteKLDiv P (u := g_proj) (v := f_w ∘ h_w)
    (fun x ↦ interior_subset (hg_proj_mem x)) (fun x ↦ hf_w (h_w x))
  have hbg_fs_proj := expBregman_negEntropyGen_eq_expDiscreteKLDiv P (u := f_s ∘ h_s) (v := g_proj)
    (fun x ↦ interior_subset (hf_s_mem x)) hg_proj_mem
  have hbg_fs_fw := expBregman_negEntropyGen_eq_expDiscreteKLDiv P (u := f_s ∘ h_s) (v := f_w ∘ h_w)
    (fun x ↦ interior_subset (hf_s_mem x)) (fun x ↦ hf_w (h_w x))
  have hkl_g_proj :
      expPMF P (fun x ↦ InformationTheory.discreteKLDiv
          (simplexEmbed (g x)) (simplexEmbed (g_proj x))) ≤
        expPMF P (fun x ↦ InformationTheory.discreteKLDiv
            (simplexEmbed (g x)) (simplexEmbed (f_w (h_w x)))) -
          expPMF P (fun x ↦ InformationTheory.discreteKLDiv
            (simplexEmbed (f_s (h_s x))) (simplexEmbed (f_w (h_w x)))) +
          ε + gap := by
    rw [hbg_g_proj, hbg_proj_fw, hbg_g_fw] at hpyth_g
    rw [hbg_proj_fw] at hinf_le_proj
    dsimp only [Function.comp_apply] at hpyth_g hinf_le_proj
    linarith
  have hkl_fs_proj :
      expPMF P (fun x ↦ InformationTheory.discreteKLDiv
          (simplexEmbed (f_s (h_s x))) (simplexEmbed (g_proj x))) ≤
        gap + ε := by
    rw [hbg_fs_proj, hbg_proj_fw, hbg_fs_fw] at hpyth_fs
    rw [hbg_proj_fw] at hinf_le_proj
    dsimp only [Function.comp_apply] at hpyth_fs hinf_le_proj
    linarith
  have hdiff_pt : ∀ x : X,
      |InformationTheory.discreteKLDiv (simplexEmbed (g x)) (simplexEmbed (g_proj x)) -
        InformationTheory.discreteKLDiv (simplexEmbed (g x)) (simplexEmbed (f_s (h_s x)))| ≤
        M_max x * Real.sqrt (2 * InformationTheory.discreteKLDiv
          (simplexEmbed (f_s (h_s x))) (simplexEmbed (g_proj x))) :=
    fun x ↦ by
      have hg_o := simplexEmbed_mem_openSimplex (hg x)
      have hgp_o := simplexEmbed_mem_openSimplex (hg_proj_mem x)
      have hfs_o := simplexEmbed_mem_openSimplex (hf_s_mem x)
      have h1 := discreteKLDiv_sub_discreteKLDiv_abs_le hg_o hgp_o hfs_o
      have h2 := sup_abs_log_sub_le_of_discreteKLDiv hfs_o hgp_o
      set mval : ℝ := Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin (m + 1) ↦ min (simplexEmbed (f_s (h_s x)) j) (simplexEmbed (g_proj x) j))
      have hMmax_pos : 0 < M_max x :=
        lt_of_lt_of_le (hMx_pos x 0)
          (Finset.le_sup' (fun i : Fin (m + 1) ↦ M_x x i) (Finset.mem_univ (0 : Fin (m + 1))))
      have hinv_le_mval : (M_max x)⁻¹ ≤ mval := by
        rw [Finset.le_inf'_iff]
        intro j _
        have hMj_le : M_x x j ≤ M_max x :=
          Finset.le_sup' (fun i : Fin (m + 1) ↦ M_x x i) (Finset.mem_univ j)
        have hinv_j : (M_max x)⁻¹ ≤ (M_x x j)⁻¹ := inv_anti₀ (hMx_pos x j) hMj_le
        exact le_min (le_trans hinv_j (hW_lower (f_s ∘ h_s) hf_s_comp_W x j))
          (le_trans hinv_j (hW_lower g_proj hg_proj_W x j))
      have h3 : Real.sqrt (2 * InformationTheory.discreteKLDiv
            (simplexEmbed (f_s (h_s x))) (simplexEmbed (g_proj x))) / mval ≤
          M_max x * Real.sqrt (2 * InformationTheory.discreteKLDiv
            (simplexEmbed (f_s (h_s x))) (simplexEmbed (g_proj x))) := by
        calc Real.sqrt (2 * InformationTheory.discreteKLDiv
                (simplexEmbed (f_s (h_s x))) (simplexEmbed (g_proj x))) / mval
            ≤ Real.sqrt (2 * InformationTheory.discreteKLDiv
                  (simplexEmbed (f_s (h_s x))) (simplexEmbed (g_proj x))) / (M_max x)⁻¹ :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (inv_pos.mpr hMmax_pos) hinv_le_mval
          _ = M_max x * Real.sqrt (2 * InformationTheory.discreteKLDiv
                (simplexEmbed (f_s (h_s x))) (simplexEmbed (g_proj x))) := by
              rw [div_inv_eq_mul, mul_comm]
      exact (h1.trans h2).trans h3
  have hkl_nonneg : ∀ x : X,
      0 ≤ 2 * InformationTheory.discreteKLDiv
        (simplexEmbed (f_s (h_s x))) (simplexEmbed (g_proj x)) := fun x ↦ by
    have h0 : 0 ≤ bregmanDivergence negEntropyGen (f_s (h_s x)) (g_proj x) :=
      bregmanDivergence_nonneg_of_convexOn (TauCeti.convex_fullSimplex m).interior
        (strictConvexOn_negEntropyGen m).convexOn
        (fun u hu ↦
          ((contDiffOn_negEntropyGen m).differentiableOn one_ne_zero u hu).differentiableAt
            (isOpen_interior.mem_nhds hu))
        (f_s (h_s x)) (hf_s_mem x) (g_proj x) (hg_proj_mem x)
    rw [bregmanDivergence_negEntropyGen_eq_discreteKLDiv
      (interior_subset (hf_s_mem x)) (hg_proj_mem x)] at h0
    linarith
  have hdiff_exp :
      |expPMF P (fun x ↦ InformationTheory.discreteKLDiv
          (simplexEmbed (g x)) (simplexEmbed (g_proj x))) -
        expPMF P (fun x ↦ InformationTheory.discreteKLDiv
          (simplexEmbed (g x)) (simplexEmbed (f_s (h_s x))))| ≤
        Real.sqrt (expPMF P (fun x ↦ (M_max x) ^ 2)) *
          Real.sqrt ((1 / (4 * (k : ℝ))) * (∑ i : Fin (m + 1), ρ i) + 2 * ε) := by
    rw [← expPMF_sub]
    have h1 := abs_expPMF_le P (fun x ↦
      InformationTheory.discreteKLDiv (simplexEmbed (g x)) (simplexEmbed (g_proj x)) -
        InformationTheory.discreteKLDiv (simplexEmbed (g x)) (simplexEmbed (f_s (h_s x))))
    have h2 := expPMF_mono P hdiff_pt
    have h3 := expPMF_mul_sqrt_le P (a := M_max) hkl_nonneg
    have h4 : expPMF P (fun x ↦
        2 * InformationTheory.discreteKLDiv
          (simplexEmbed (f_s (h_s x))) (simplexEmbed (g_proj x))) ≤
        (1 / (4 * (k : ℝ))) * (∑ i : Fin (m + 1), ρ i) + 2 * ε := by
      rw [expPMF_mul_left]
      have h2gap : 2 * (gap + ε) = (1 / (4 * (k : ℝ))) * (∑ i : Fin (m + 1), ρ i) + 2 * ε := by
        simp only [gap]; ring
      linarith
    have h5 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4)
      (Real.sqrt_nonneg (expPMF P (fun x ↦ (M_max x) ^ 2)))
    exact ((h1.trans h2).trans h3).trans h5
  have hkl_final :
      expPMF P (fun x ↦ InformationTheory.discreteKLDiv
          (simplexEmbed (g x)) (simplexEmbed (f_s (h_s x)))) ≤
        expPMF P (fun x ↦ InformationTheory.discreteKLDiv
            (simplexEmbed (g x)) (simplexEmbed (f_w (h_w x)))) -
          expPMF P (fun x ↦ InformationTheory.discreteKLDiv
            (simplexEmbed (f_s (h_s x))) (simplexEmbed (f_w (h_w x)))) +
          ε + gap +
          Real.sqrt (expPMF P (fun x ↦ (M_max x) ^ 2)) *
            Real.sqrt ((1 / (4 * (k : ℝ))) * (∑ i : Fin (m + 1), ρ i) + 2 * ε) := by
    have hsub := neg_le_of_abs_le hdiff_exp
    linarith
  have hxe_fs :
      expPMF P (fun x ↦ multiCrossEntropy (simplexEmbed (g x)) (simplexEmbed (f_s (h_s x)))) =
        expPMF P (fun x ↦ InformationTheory.discreteKLDiv
            (simplexEmbed (g x)) (simplexEmbed (f_s (h_s x)))) +
          expPMF P (fun x ↦ InformationTheory.finiteShannonEntropy (simplexEmbed (g x))) := by
    rw [← expPMF_add]
    congr 1
    ext x
    exact multiCrossEntropy_eq_discreteKLDiv_add_finiteShannonEntropy
      (Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex (hg x))).1
      (Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex (hf_s_mem x))).1
  have hxe_fw :
      expPMF P (fun x ↦ multiCrossEntropy (simplexEmbed (g x)) (simplexEmbed (f_w (h_w x)))) =
        expPMF P (fun x ↦ InformationTheory.discreteKLDiv
            (simplexEmbed (g x)) (simplexEmbed (f_w (h_w x)))) +
          expPMF P (fun x ↦ InformationTheory.finiteShannonEntropy (simplexEmbed (g x))) := by
    rw [← expPMF_add]
    congr 1
    ext x
    exact multiCrossEntropy_eq_discreteKLDiv_add_finiteShannonEntropy
      (Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex (hg x))).1
      (Convexity.mem_openSimplex_iff.mp (simplexEmbed_mem_openSimplex (hf_w (h_w x)))).1
  rw [hxe_fs, hxe_fw]
  linarith

/-- Multi-class non-convex misfit-gain inequality: for any regularized predictor class
$\mathcal{F}$ realizing $g$, there exists $C \ge 0$ independent of $k$ such that near-optimal
predictors in $\mathrm{co}^k \mathcal{F}$ satisfy the cross-entropy misfit-gain inequality up
to $C \sqrt{c / k}$. -/
theorem multiClass_misfit_gain_nonconvex {X : Type*} [Fintype X]
    (P : PMF X) (hP : ∀ x, P x ≠ 0) {m d_s d_w : ℕ}
    {h_s : X → EuclideanSpace ℝ (Fin d_s)} {h_w : X → EuclideanSpace ℝ (Fin d_w)}
    {f_w : EuclideanSpace ℝ (Fin d_w) → EuclideanSpace ℝ (Fin m)}
    (hf_w : ∀ v, f_w v ∈ interior (TauCeti.fullSimplex m))
    {g : X → EuclideanSpace ℝ (Fin m)} (hg : ∀ x, g x ∈ interior (TauCeti.fullSimplex m))
    {F : Set (EuclideanSpace ℝ (Fin d_s) → EuclideanSpace ℝ (Fin m))}
    (hF_mem : ∀ f ∈ F, ∀ v, f v ∈ interior (TauCeti.fullSimplex m))
    (hreal : ∃ f_star ∈ F, g = f_star ∘ h_s)
    (hreg : ∀ x : X, ∀ i : Fin (m + 1),
      BddAbove {r : ℝ | ∃ f ∈ F, r = (simplexEmbed (f (h_s x)) i)⁻¹}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∃ δ : ℝ, 0 < δ ∧
      ∀ f_s ∈ kConvexHull k F,
        expPMF P (fun x ↦ InformationTheory.discreteKLDiv
            (simplexEmbed (f_s (h_s x))) (simplexEmbed (f_w (h_w x)))) ≤
          sInf {r : ℝ | ∃ f ∈ kConvexHull k F,
            r = expPMF P (fun x ↦ InformationTheory.discreteKLDiv
              (simplexEmbed (f (h_s x))) (simplexEmbed (f_w (h_w x))))} + δ →
        expPMF P (fun x ↦ multiCrossEntropy (simplexEmbed (g x)) (simplexEmbed (f_s (h_s x)))) ≤
          expPMF P (fun x ↦ multiCrossEntropy (simplexEmbed (g x)) (simplexEmbed (f_w (h_w x)))) -
            expPMF P (fun x ↦ InformationTheory.discreteKLDiv
              (simplexEmbed (f_s (h_s x))) (simplexEmbed (f_w (h_w x)))) +
            C * Real.sqrt (((m + 1 : ℕ) : ℝ) / (k : ℝ)) := by
  let M_x : X → Fin (m + 1) → ℝ :=
    fun x i ↦ sSup {r : ℝ | ∃ f ∈ F, r = (simplexEmbed (f (h_s x)) i)⁻¹}
  let ρ : Fin (m + 1) → ℝ := fun i ↦ expPMF P (fun x ↦ M_x x i)
  let M_max : X → ℝ :=
    fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ M_x x i)
  let S : ℝ := ∑ i : Fin (m + 1), ρ i
  let B₂ : ℝ := Real.sqrt (expPMF P (fun x ↦ (M_max x) ^ 2))
  let c : ℝ := ((m + 1 : ℕ) : ℝ)
  obtain ⟨f_star, hf_star, hg_eq⟩ := hreal
  have hMx_nonneg : ∀ x i, 0 ≤ M_x x i := fun x i ↦ by
    have hpos : 0 < (simplexEmbed (f_star (h_s x)) i)⁻¹ :=
      inv_pos.mpr
        ((Convexity.mem_openSimplex_iff.mp
          (simplexEmbed_mem_openSimplex (hF_mem f_star hf_star (h_s x)))).1 i)
    exact le_trans hpos.le (le_csSup (hreg x i) ⟨f_star, hf_star, rfl⟩)
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun i _ ↦ expPMF_nonneg P fun x ↦ hMx_nonneg x i
  have hc_pos : 0 < c := by positivity
  have hc_ge_one : (1 : ℝ) ≤ c := by
    dsimp only [c]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  let C : ℝ := 1 + S / 8 + B₂ * Real.sqrt ((S / 4 + 2) / c)
  have hC_nonneg : 0 ≤ C := by
    have h1 : 0 ≤ S / 8 := by positivity
    have h2 : 0 ≤ B₂ * Real.sqrt ((S / 4 + 2) / c) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    dsimp only [C]
    linarith
  refine ⟨C, hC_nonneg, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), by positivity, fun f_s hf_s hf_s_opt ↦ ?_⟩
  have hexp := multiClass_misfit_gain_nonconvex_explicit P hP hf_w hg hF_mem
    ⟨f_star, hf_star, hg_eq⟩ hreg hk hf_s hf_s_opt
  dsimp only at hexp
  have hinv_le_sqrt : 1 / (k : ℝ) ≤ Real.sqrt (c / (k : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, one_pow]
    have hsq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    calc 1 / (k : ℝ) ^ 2 ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk_pos hsq
      _ ≤ c / (k : ℝ) := div_le_div_of_nonneg_right hc_ge_one hk_pos.le
  have hterm1 : (1 / (8 * (k : ℝ))) * S ≤ (S / 8) * Real.sqrt (c / (k : ℝ)) := by
    have heq : (1 / (8 * (k : ℝ))) * S = (S / 8) * (1 / (k : ℝ)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hinv_le_sqrt (by positivity)
  have hterm2 :
      B₂ * Real.sqrt ((1 / (4 * (k : ℝ))) * S + 2 * (1 / (k : ℝ))) =
        B₂ * Real.sqrt ((S / 4 + 2) / c) * Real.sqrt (c / (k : ℝ)) := by
    have hid : (1 / (4 * (k : ℝ))) * S + 2 * (1 / (k : ℝ)) =
        ((S / 4 + 2) / c) * (c / (k : ℝ)) := by
      field_simp [hc_pos.ne', hk_pos.ne']
    rw [hid, Real.sqrt_mul (by positivity), mul_assoc]
  have herr :
      1 / (k : ℝ) + (1 / (8 * (k : ℝ))) * S +
        B₂ * Real.sqrt ((1 / (4 * (k : ℝ))) * S + 2 * (1 / (k : ℝ))) ≤
        C * Real.sqrt (c / (k : ℝ)) := by
    rw [hterm2]
    have hC_mul : C * Real.sqrt (c / (k : ℝ)) =
        Real.sqrt (c / (k : ℝ)) + (S / 8) * Real.sqrt (c / (k : ℝ)) +
          B₂ * Real.sqrt ((S / 4 + 2) / c) * Real.sqrt (c / (k : ℝ)) := by
      simp only [C]; ring
    linarith
  linarith

end MultiClassNonConvex

/-! ### 2. Binary Non-Convex Misfit-Gain Theorem -/

section BinaryNonConvex

private def toEucl1 (p : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ p)

private lemma toEucl1_apply (p : ℝ) (i : Fin 1) : toEucl1 p i = p := rfl

private lemma toEucl1_mem_interior_fullSimplex {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    toEucl1 p ∈ interior (TauCeti.fullSimplex 1) := by
  rw [TauCeti.mem_interior_fullSimplex_iff]
  refine ⟨fun _ ↦ hp0, ?_⟩
  simpa [toEucl1_apply] using hp1

private lemma simplexEmbed_toEucl1 (p : ℝ) :
    simplexEmbed (toEucl1 p) = ProbabilityTheory.binaryPrior p := by
  ext i
  fin_cases i
  · change simplexEmbed (toEucl1 p) (0 : Fin 1).castSucc = ProbabilityTheory.binaryPrior p 0
    rw [simplexEmbed_castSucc, toEucl1_apply, ProbabilityTheory.binaryPrior_zero]
  · change simplexEmbed (toEucl1 p) (Fin.last 1) = ProbabilityTheory.binaryPrior p 1
    rw [simplexEmbed_last, ProbabilityTheory.binaryPrior_one]
    simp [toEucl1_apply]

private lemma toEucl1_sum_smul {k : ℕ} (w : Fin k → ℝ) (y : Fin k → ℝ) :
    toEucl1 (∑ i : Fin k, w i * y i) = ∑ i : Fin k, w i • toEucl1 (y i) := by
  ext j
  change ∑ i : Fin k, w i * y i =
    (EuclideanSpace.proj (𝕜 := ℝ) j) (∑ i : Fin k, w i • toEucl1 (y i))
  simp [map_sum, toEucl1_apply]

/-- Binary non-convex misfit-gain inequality: for any regularized class $\mathcal{F}$ of
$(0, 1)$-valued predictors realizing $g$, there exists $C \ge 0$ independent of $k$ such that
near-optimal predictors in $\mathrm{co}^k \mathcal{F}$ satisfy the binary cross-entropy
misfit-gain inequality up to $C / \sqrt{k}$. -/
theorem binary_misfit_gain_nonconvex {X : Type*} [Fintype X]
    (P : PMF X) (hP : ∀ x, P x ≠ 0) {d_s d_w : ℕ}
    {h_s : X → EuclideanSpace ℝ (Fin d_s)} {h_w : X → EuclideanSpace ℝ (Fin d_w)}
    {f_w : EuclideanSpace ℝ (Fin d_w) → ℝ} (hf_w : ∀ v, 0 < f_w v ∧ f_w v < 1)
    {g : X → ℝ} (hg : ∀ x, 0 < g x ∧ g x < 1)
    {F : Set (EuclideanSpace ℝ (Fin d_s) → ℝ)}
    (hF_mem : ∀ f ∈ F, ∀ v, 0 < f v ∧ f v < 1)
    (hreal : ∃ f_star ∈ F, g = f_star ∘ h_s)
    (hreg : (∀ x : X, BddAbove {r : ℝ | ∃ f ∈ F, r = (f (h_s x))⁻¹}) ∧
      (∀ x : X, BddAbove {r : ℝ | ∃ f ∈ F, r = (1 - f (h_s x))⁻¹})) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∃ δ : ℝ, 0 < δ ∧
      ∀ f_s ∈ kConvexHull k F,
        expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f_s (h_s x)) (f_w (h_w x))) ≤
          sInf {r : ℝ | ∃ f ∈ kConvexHull k F,
            r = expPMF P (fun x ↦
              InformationTheory.binaryKLDiv (f (h_s x)) (f_w (h_w x)))} + δ →
        expPMF P (fun x ↦ binCrossEntropy (g x) (f_s (h_s x))) ≤
          expPMF P (fun x ↦ binCrossEntropy (g x) (f_w (h_w x))) -
            expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f_s (h_s x)) (f_w (h_w x))) +
            C * (1 / Real.sqrt (k : ℝ)) := by
  let lift : (EuclideanSpace ℝ (Fin d_s) → ℝ) →
      (EuclideanSpace ℝ (Fin d_s) → EuclideanSpace ℝ (Fin 1)) :=
    fun f v ↦ toEucl1 (f v)
  let F₁ : Set (EuclideanSpace ℝ (Fin d_s) → EuclideanSpace ℝ (Fin 1)) := lift '' F
  let f_w₁ : EuclideanSpace ℝ (Fin d_w) → EuclideanSpace ℝ (Fin 1) := fun v ↦ toEucl1 (f_w v)
  let g₁ : X → EuclideanSpace ℝ (Fin 1) := fun x ↦ toEucl1 (g x)
  have hf_w₁ : ∀ v, f_w₁ v ∈ interior (TauCeti.fullSimplex 1) := fun v ↦
    toEucl1_mem_interior_fullSimplex (hf_w v).1 (hf_w v).2
  have hg₁ : ∀ x, g₁ x ∈ interior (TauCeti.fullSimplex 1) := fun x ↦
    toEucl1_mem_interior_fullSimplex (hg x).1 (hg x).2
  have hF₁_mem : ∀ f ∈ F₁, ∀ v, f v ∈ interior (TauCeti.fullSimplex 1) := by
    rintro _ ⟨f, hf, rfl⟩ v
    exact toEucl1_mem_interior_fullSimplex (hF_mem f hf v).1 (hF_mem f hf v).2
  have hreal₁ : ∃ f_star ∈ F₁, g₁ = f_star ∘ h_s := by
    obtain ⟨f_star, hf_star, hg_eq⟩ := hreal
    refine ⟨lift f_star, ⟨f_star, hf_star, rfl⟩, ?_⟩
    ext x i
    simp [g₁, lift, hg_eq]
  have hreg₁ : ∀ x : X, ∀ i : Fin 2,
      BddAbove {r : ℝ | ∃ f ∈ F₁, r = (simplexEmbed (f (h_s x)) i)⁻¹} := fun x i ↦ by
    fin_cases i
    · change BddAbove {r : ℝ | ∃ f ∈ F₁, r = (simplexEmbed (f (h_s x)) 0)⁻¹}
      have heq : {r : ℝ | ∃ f ∈ F₁, r = (simplexEmbed (f (h_s x)) 0)⁻¹} =
          {r : ℝ | ∃ f ∈ F, r = (f (h_s x))⁻¹} := by
        ext r
        constructor
        · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
          exact ⟨f, hf, by simp [lift, simplexEmbed_toEucl1, ProbabilityTheory.binaryPrior_zero]⟩
        · rintro ⟨f, hf, rfl⟩
          exact ⟨lift f, ⟨f, hf, rfl⟩,
            by simp [lift, simplexEmbed_toEucl1, ProbabilityTheory.binaryPrior_zero]⟩
      rw [heq]
      exact hreg.1 x
    · change BddAbove {r : ℝ | ∃ f ∈ F₁, r = (simplexEmbed (f (h_s x)) 1)⁻¹}
      have heq : {r : ℝ | ∃ f ∈ F₁, r = (simplexEmbed (f (h_s x)) 1)⁻¹} =
          {r : ℝ | ∃ f ∈ F, r = (1 - f (h_s x))⁻¹} := by
        ext r
        constructor
        · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
          exact ⟨f, hf, by simp [lift, simplexEmbed_toEucl1, ProbabilityTheory.binaryPrior_one]⟩
        · rintro ⟨f, hf, rfl⟩
          exact ⟨lift f, ⟨f, hf, rfl⟩,
            by simp [lift, simplexEmbed_toEucl1, ProbabilityTheory.binaryPrior_one]⟩
      rw [heq]
      exact hreg.2 x
  have hlift_kconv : ∀ k : ℕ, lift '' kConvexHull k F = kConvexHull k F₁ := fun k ↦ by
    ext u
    constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨fs, w, hfs, hw, hsum, rfl⟩ := mem_kConvexHull_iff.mp hf
      rw [mem_kConvexHull_iff]
      refine ⟨fun i ↦ lift (fs i), w, fun i ↦ ⟨fs i, hfs i, rfl⟩, hw, hsum, ?_⟩
      ext v j
      simp only [lift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toEucl1_sum_smul]
    · intro hu
      obtain ⟨us, w, hus, hw, hsum, rfl⟩ := mem_kConvexHull_iff.mp hu
      choose fs hfs hlift_eq using hus
      refine ⟨∑ i : Fin k, w i • fs i, mem_kConvexHull_iff.mpr ⟨fs, w, hfs, hw, hsum, rfl⟩, ?_⟩
      ext v j
      simp only [lift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toEucl1_sum_smul]
      simp [← hlift_eq, lift]
  obtain ⟨C₁, hC₁_nonneg, hmain⟩ :=
    multiClass_misfit_gain_nonconvex P hP (h_w := h_w) hf_w₁ hg₁ hF₁_mem hreal₁ hreg₁
  refine ⟨C₁ * Real.sqrt 2, mul_nonneg hC₁_nonneg (Real.sqrt_nonneg _), fun k hk ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hk_bound⟩ := hmain k hk
  refine ⟨δ, hδ_pos, fun f_s hf_s hf_s_opt ↦ ?_⟩
  have hset_kl :
      {r : ℝ | ∃ f ∈ kConvexHull k F₁,
        r = expPMF P (fun x ↦ InformationTheory.discreteKLDiv
          (simplexEmbed (f (h_s x))) (simplexEmbed (f_w₁ (h_w x))))} =
      {r : ℝ | ∃ f ∈ kConvexHull k F,
        r = expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f (h_s x)) (f_w (h_w x)))} := by
    ext r
    constructor
    · rintro ⟨f', hf', rfl⟩
      rw [← hlift_kconv k] at hf'
      obtain ⟨f, hf, rfl⟩ := hf'
      refine ⟨f, hf, ?_⟩
      congr 1; ext x
      dsimp only [lift, f_w₁]
      rw [simplexEmbed_toEucl1, simplexEmbed_toEucl1, binaryKLDiv_eq_discreteKLDiv]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨lift f, by rw [← hlift_kconv k]; exact ⟨f, hf, rfl⟩, ?_⟩
      congr 1; ext x
      dsimp only [lift, f_w₁]
      rw [simplexEmbed_toEucl1, simplexEmbed_toEucl1, binaryKLDiv_eq_discreteKLDiv]
  have hf_s₁ : lift f_s ∈ kConvexHull k F₁ := by
    rw [← hlift_kconv k]; exact ⟨f_s, hf_s, rfl⟩
  have hkl_fs :
      expPMF P (fun x ↦ InformationTheory.discreteKLDiv
          (simplexEmbed (lift f_s (h_s x))) (simplexEmbed (f_w₁ (h_w x)))) =
        expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f_s (h_s x)) (f_w (h_w x))) := by
    congr 1; ext x
    dsimp only [lift, f_w₁]
    rw [simplexEmbed_toEucl1, simplexEmbed_toEucl1, binaryKLDiv_eq_discreteKLDiv]
  have hxe_fs :
      expPMF P (fun x ↦
          multiCrossEntropy (simplexEmbed (g₁ x)) (simplexEmbed (lift f_s (h_s x)))) =
        expPMF P (fun x ↦ binCrossEntropy (g x) (f_s (h_s x))) := by
    congr 1; ext x
    dsimp only [lift, g₁]
    rw [simplexEmbed_toEucl1, simplexEmbed_toEucl1, binCrossEntropy_eq_multiCrossEntropy]
  have hxe_fw :
      expPMF P (fun x ↦
          multiCrossEntropy (simplexEmbed (g₁ x)) (simplexEmbed (f_w₁ (h_w x)))) =
        expPMF P (fun x ↦ binCrossEntropy (g x) (f_w (h_w x))) := by
    congr 1; ext x
    dsimp only [g₁, f_w₁]
    rw [simplexEmbed_toEucl1, simplexEmbed_toEucl1, binCrossEntropy_eq_multiCrossEntropy]
  have hopt₁ :
      expPMF P (fun x ↦ InformationTheory.discreteKLDiv
          (simplexEmbed (lift f_s (h_s x))) (simplexEmbed (f_w₁ (h_w x)))) ≤
        sInf {r : ℝ | ∃ f ∈ kConvexHull k F₁,
          r = expPMF P (fun x ↦ InformationTheory.discreteKLDiv
            (simplexEmbed (f (h_s x))) (simplexEmbed (f_w₁ (h_w x))))} + δ := by
    rw [hkl_fs, hset_kl]
    exact hf_s_opt
  have hres := hk_bound (lift f_s) hf_s₁ hopt₁
  rw [hxe_fs, hxe_fw, hkl_fs] at hres
  have hsqrt_eq :
      C₁ * Real.sqrt (((1 + 1 : ℕ) : ℝ) / (k : ℝ)) =
        C₁ * Real.sqrt 2 * (1 / Real.sqrt (k : ℝ)) := by
    have h2 : (((1 + 1 : ℕ) : ℝ) / (k : ℝ)) = (2 : ℝ) / (k : ℝ) := by norm_num
    rw [h2, Real.sqrt_div (by norm_num)]
    ring
  rwa [hsqrt_eq] at hres

end BinaryNonConvex

/-! ### 3. Joint Non-Vacuity Witnesses -/

section NonVacuity

private noncomputable def uniformBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    exact ENNReal.add_halves 1)

private lemma uniformBoolPMF_apply (b : Bool) : uniformBoolPMF b = 1 / 2 := by
  simp [uniformBoolPMF]

/-- Non-degenerate non-convex binary witness on `X = Bool` with uniform `PMF` jointly satisfying
all hypotheses of `binary_misfit_gain_nonconvex` (with non-constant `g`, `f_w ∘ h_w ≠ g`, and
strictly non-convex two-element class `F`) together with its conclusion. -/
theorem nonvacuity_binary_nonconvex_witness :
    ∃ (P : PMF Bool) (h_s : Bool → EuclideanSpace ℝ (Fin 1))
      (h_w : Bool → EuclideanSpace ℝ (Fin 1))
      (f_w : EuclideanSpace ℝ (Fin 1) → ℝ) (g : Bool → ℝ)
      (F : Set (EuclideanSpace ℝ (Fin 1) → ℝ)),
      (P true = 1 / 2 ∧ P false = 1 / 2) ∧
      (∀ x, P x ≠ 0) ∧
      (g true ≠ g false) ∧
      (f_w ∘ h_w ≠ g) ∧
      (¬ Convex ℝ F) ∧
      (∀ v, 0 < f_w v ∧ f_w v < 1) ∧
      (∀ x, 0 < g x ∧ g x < 1) ∧
      (∀ f ∈ F, ∀ v, 0 < f v ∧ f v < 1) ∧
      (∃ f_star ∈ F, g = f_star ∘ h_s) ∧
      ((∀ x, BddAbove {r : ℝ | ∃ f ∈ F, r = (f (h_s x))⁻¹}) ∧
        (∀ x, BddAbove {r : ℝ | ∃ f ∈ F, r = (1 - f (h_s x))⁻¹})) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∃ δ : ℝ, 0 < δ ∧
        ∀ f_s ∈ kConvexHull k F,
          expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f_s (h_s x)) (f_w (h_w x))) ≤
            sInf {r : ℝ | ∃ f ∈ kConvexHull k F,
              r = expPMF P (fun x ↦
                InformationTheory.binaryKLDiv (f (h_s x)) (f_w (h_w x)))} + δ →
          expPMF P (fun x ↦ binCrossEntropy (g x) (f_s (h_s x))) ≤
            expPMF P (fun x ↦ binCrossEntropy (g x) (f_w (h_w x))) -
              expPMF P (fun x ↦ InformationTheory.binaryKLDiv (f_s (h_s x)) (f_w (h_w x))) +
              C * (1 / Real.sqrt (k : ℝ))) := by
  let P : PMF Bool := uniformBoolPMF
  let h_s : Bool → EuclideanSpace ℝ (Fin 1) :=
    fun b ↦ toEucl1 (if b then (1 : ℝ) else 0)
  let h_w : Bool → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let f_w : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let g : Bool → ℝ := fun b ↦ if b then (1 / 4 : ℝ) else (3 / 4 : ℝ)
  let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun v ↦ if v 0 = 1 then (1 / 4 : ℝ) else (3 / 4 : ℝ)
  let f₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ (1 / 3 : ℝ)
  let F : Set (EuclideanSpace ℝ (Fin 1) → ℝ) := {f₁, f₂}
  have hP_val : P true = 1 / 2 ∧ P false = 1 / 2 :=
    ⟨uniformBoolPMF_apply true, uniformBoolPMF_apply false⟩
  have hP : ∀ x : Bool, P x ≠ 0 := by
    intro x
    cases x <;> simp [hP_val.1, hP_val.2]
  have hg_nc : g true ≠ g false := by norm_num [g]
  have hfw_ne_g : f_w ∘ h_w ≠ g := by
    intro h
    have hval := congrFun h true
    norm_num [f_w, h_w, g] at hval
  have hF_not_conv : ¬ Convex ℝ F := by
    intro hconv
    have hmid : (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂ ∈ F :=
      hconv (Set.mem_insert f₁ {f₂}) (Set.mem_insert_of_mem f₁ (Set.mem_singleton f₂))
        (by norm_num) (by norm_num) (by norm_num)
    rcases hmid with h1 | h2
    · have hv := congrFun h1 (h_s true)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f₁, f₂, h_s, toEucl1_apply,
        ↓reduceIte] at hv
      norm_num at hv
    · have hv := congrFun h2 (h_s true)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f₁, f₂, h_s, toEucl1_apply,
        ↓reduceIte] at hv
      norm_num at hv
  have hf_w : ∀ v, 0 < f_w v ∧ f_w v < 1 := fun _ ↦ by norm_num [f_w]
  have hg : ∀ x, 0 < g x ∧ g x < 1 := fun x ↦ by cases x <;> norm_num [g]
  have hF_mem : ∀ f ∈ F, ∀ v, 0 < f v ∧ f v < 1 := by
    rintro f (rfl | rfl) v
    · dsimp only [f₁]; split_ifs <;> norm_num
    · norm_num [f₂]
  have hreal : ∃ f_star ∈ F, g = f_star ∘ h_s := by
    refine ⟨f₁, Set.mem_insert f₁ {f₂}, ?_⟩
    ext b
    cases b <;> simp [g, f₁, h_s, toEucl1_apply]
  have hreg : (∀ x, BddAbove {r : ℝ | ∃ f ∈ F, r = (f (h_s x))⁻¹}) ∧
      (∀ x, BddAbove {r : ℝ | ∃ f ∈ F, r = (1 - f (h_s x))⁻¹}) := by
    refine ⟨fun x ↦ ⟨4, ?_⟩, fun x ↦ ⟨4, ?_⟩⟩
    · rintro _ ⟨f, rfl | rfl, rfl⟩
      · cases x <;> norm_num [f₁, h_s, toEucl1_apply]
      · norm_num [f₂]
    · rintro _ ⟨f, rfl | rfl, rfl⟩
      · cases x <;> norm_num [f₁, h_s, toEucl1_apply]
      · norm_num [f₂]
  exact ⟨P, h_s, h_w, f_w, g, F, hP_val, hP, hg_nc, hfw_ne_g, hF_not_conv,
    hf_w, hg, hF_mem, hreal, hreg,
    binary_misfit_gain_nonconvex P hP (h_w := h_w) hf_w hg hF_mem hreal hreg⟩

/-- Non-degenerate non-convex three-class (`m = 2`) witness on `X = Bool` with uniform `PMF`
jointly satisfying all hypotheses of `multiClass_misfit_gain_nonconvex` together with its
conclusion. -/
theorem nonvacuity_multiClass_nonconvex_witness :
    ∃ (P : PMF Bool) (h_s : Bool → EuclideanSpace ℝ (Fin 1))
      (h_w : Bool → EuclideanSpace ℝ (Fin 1))
      (f_w : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (g : Bool → EuclideanSpace ℝ (Fin 2))
      (F : Set (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))),
      (P true = 1 / 2 ∧ P false = 1 / 2) ∧
      (∀ x, P x ≠ 0) ∧
      (g true ≠ g false) ∧
      (f_w ∘ h_w ≠ g) ∧
      (¬ Convex ℝ F) ∧
      (∀ v, f_w v ∈ interior (TauCeti.fullSimplex 2)) ∧
      (∀ x, g x ∈ interior (TauCeti.fullSimplex 2)) ∧
      (∀ f ∈ F, ∀ v, f v ∈ interior (TauCeti.fullSimplex 2)) ∧
      (∃ f_star ∈ F, g = f_star ∘ h_s) ∧
      (∀ x : Bool, ∀ i : Fin 3,
        BddAbove {r : ℝ | ∃ f ∈ F, r = (simplexEmbed (f (h_s x)) i)⁻¹}) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∃ δ : ℝ, 0 < δ ∧
        ∀ f_s ∈ kConvexHull k F,
          expPMF P (fun x ↦ InformationTheory.discreteKLDiv
              (simplexEmbed (f_s (h_s x))) (simplexEmbed (f_w (h_w x)))) ≤
            sInf {r : ℝ | ∃ f ∈ kConvexHull k F,
              r = expPMF P (fun x ↦ InformationTheory.discreteKLDiv
                (simplexEmbed (f (h_s x))) (simplexEmbed (f_w (h_w x))))} + δ →
          expPMF P (fun x ↦ multiCrossEntropy (simplexEmbed (g x))
              (simplexEmbed (f_s (h_s x)))) ≤
            expPMF P (fun x ↦ multiCrossEntropy (simplexEmbed (g x))
                (simplexEmbed (f_w (h_w x)))) -
              expPMF P (fun x ↦ InformationTheory.discreteKLDiv
                (simplexEmbed (f_s (h_s x))) (simplexEmbed (f_w (h_w x)))) +
              C * Real.sqrt (((2 + 1 : ℕ) : ℝ) / (k : ℝ))) := by
  let P : PMF Bool := uniformBoolPMF
  let h_s : Bool → EuclideanSpace ℝ (Fin 1) :=
    fun b ↦ toEucl1 (if b then (1 : ℝ) else 0)
  let h_w : Bool → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let p_true : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
  let p_false : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 4]
  let p_weak : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 1 / 3]
  let p_alt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 5, 2 / 5]
  let f_w : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ p_weak
  let g : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then p_true else p_false
  let f₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ if v 0 = 1 then p_true else p_false
  let f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ p_alt
  let F : Set (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2)) := {f₁, f₂}
  have hp_true : p_true ∈ interior (TauCeti.fullSimplex 2) := by
    rw [TauCeti.mem_interior_fullSimplex_iff]
    refine ⟨fun i ↦ ?_, by simp [p_true, Fin.sum_univ_two]; norm_num⟩
    fin_cases i <;> norm_num [p_true]
  have hp_false : p_false ∈ interior (TauCeti.fullSimplex 2) := by
    rw [TauCeti.mem_interior_fullSimplex_iff]
    refine ⟨fun i ↦ ?_, by simp [p_false, Fin.sum_univ_two]; norm_num⟩
    fin_cases i <;> norm_num [p_false]
  have hp_weak : p_weak ∈ interior (TauCeti.fullSimplex 2) := by
    rw [TauCeti.mem_interior_fullSimplex_iff]
    refine ⟨fun i ↦ ?_, by simp [p_weak, Fin.sum_univ_two]; norm_num⟩
    fin_cases i <;> norm_num [p_weak]
  have hp_alt : p_alt ∈ interior (TauCeti.fullSimplex 2) := by
    rw [TauCeti.mem_interior_fullSimplex_iff]
    refine ⟨fun i ↦ ?_, by simp [p_alt, Fin.sum_univ_two]; norm_num⟩
    fin_cases i <;> norm_num [p_alt]
  have hP_val : P true = 1 / 2 ∧ P false = 1 / 2 :=
    ⟨uniformBoolPMF_apply true, uniformBoolPMF_apply false⟩
  have hP : ∀ x : Bool, P x ≠ 0 := by
    intro x
    cases x <;> simp [hP_val.1, hP_val.2]
  have hg_nc : g true ≠ g false := by
    intro h
    have h0 : g true 0 = g false 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [g, p_true, p_false] at h0
  have hfw_ne_g : f_w ∘ h_w ≠ g := by
    intro h
    have h0 : (f_w ∘ h_w) true 0 = g true 0 :=
      congrArg (fun u : Bool → EuclideanSpace ℝ (Fin 2) ↦ u true 0) h
    norm_num [f_w, h_w, g, p_weak, p_true] at h0
  have hF_not_conv : ¬ Convex ℝ F := by
    intro hconv
    have hmid : (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂ ∈ F :=
      hconv (Set.mem_insert f₁ {f₂}) (Set.mem_insert_of_mem f₁ (Set.mem_singleton f₂))
        (by norm_num) (by norm_num) (by norm_num)
    rcases hmid with h1 | h2
    · have hv := congrArg (fun u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) ↦
        u (h_s true) 0) h1
      simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        f₁, f₂, h_s, toEucl1_apply, ↓reduceIte, p_true, p_alt] at hv
      norm_num at hv
    · have hv := congrArg (fun u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) ↦
        u (h_s true) 0) h2
      simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        f₁, f₂, h_s, toEucl1_apply, ↓reduceIte, p_true, p_alt] at hv
      norm_num at hv
  have hf_w : ∀ v, f_w v ∈ interior (TauCeti.fullSimplex 2) := fun _ ↦ hp_weak
  have hg : ∀ x, g x ∈ interior (TauCeti.fullSimplex 2) := fun x ↦ by
    cases x
    · exact hp_false
    · exact hp_true
  have hF_mem : ∀ f ∈ F, ∀ v, f v ∈ interior (TauCeti.fullSimplex 2) := by
    rintro f (rfl | rfl) v
    · dsimp only [f₁]; split_ifs
      · exact hp_true
      · exact hp_false
    · exact hp_alt
  have hreal : ∃ f_star ∈ F, g = f_star ∘ h_s := by
    refine ⟨f₁, Set.mem_insert f₁ {f₂}, ?_⟩
    ext b i
    cases b <;> simp [g, f₁, h_s, toEucl1_apply]
  have hreg : ∀ x : Bool, ∀ i : Fin 3,
      BddAbove {r : ℝ | ∃ f ∈ F, r = (simplexEmbed (f (h_s x)) i)⁻¹} := fun x i ↦ by
    refine ⟨5, ?_⟩
    rintro _ ⟨f, rfl | rfl, rfl⟩
    · cases x
      · simp only [f₁, h_s, toEucl1_apply, Bool.false_eq_true, ↓reduceIte, zero_ne_one]
        fin_cases i
        · change (simplexEmbed p_false (0 : Fin 2).castSucc)⁻¹ ≤ 5
          rw [simplexEmbed_castSucc]; norm_num [p_false]
        · change (simplexEmbed p_false (1 : Fin 2).castSucc)⁻¹ ≤ 5
          rw [simplexEmbed_castSucc]; norm_num [p_false]
        · change (simplexEmbed p_false (Fin.last 2))⁻¹ ≤ 5
          rw [simplexEmbed_last]; simp [p_false, Fin.sum_univ_two]; norm_num
      · simp only [f₁, h_s, toEucl1_apply, ↓reduceIte]
        fin_cases i
        · change (simplexEmbed p_true (0 : Fin 2).castSucc)⁻¹ ≤ 5
          rw [simplexEmbed_castSucc]; norm_num [p_true]
        · change (simplexEmbed p_true (1 : Fin 2).castSucc)⁻¹ ≤ 5
          rw [simplexEmbed_castSucc]; norm_num [p_true]
        · change (simplexEmbed p_true (Fin.last 2))⁻¹ ≤ 5
          rw [simplexEmbed_last]; simp [p_true, Fin.sum_univ_two]; norm_num
    · dsimp only [f₂]
      fin_cases i
      · change (simplexEmbed p_alt (0 : Fin 2).castSucc)⁻¹ ≤ 5
        rw [simplexEmbed_castSucc]; norm_num [p_alt]
      · change (simplexEmbed p_alt (1 : Fin 2).castSucc)⁻¹ ≤ 5
        rw [simplexEmbed_castSucc]; norm_num [p_alt]
      · change (simplexEmbed p_alt (Fin.last 2))⁻¹ ≤ 5
        rw [simplexEmbed_last]; simp [p_alt, Fin.sum_univ_two]; norm_num
  exact ⟨P, h_s, h_w, f_w, g, F, hP_val, hP, hg_nc, hfw_ne_g, hF_not_conv,
    hf_w, hg, hF_mem, hreal, hreg,
    multiClass_misfit_gain_nonconvex P hP (h_w := h_w) hf_w hg hF_mem hreal hreg⟩

end NonVacuity

end Papers.arxiv_2501_19105

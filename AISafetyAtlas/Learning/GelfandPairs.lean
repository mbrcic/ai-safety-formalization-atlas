module

public import AISafetyAtlas.Learning.MultiplicityFree
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient

import AISafetyAtlas.Learning.SamplingError
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-!
# Theorem 20 for compact Gelfand pairs

Let `G` be a compact group and `H` a closed subgroup, such that the square integrable functions on `G ⧸ H` are a direct sum of irreducible parts of which no two are isomorphic. Then `(G, H)` is called a Gelfand pair. A sphere with its rotations is the main example. This module estimates the mean of a
product of independent random functions on `G ⧸ H` whose laws are invariant under `G`.

* `gelfand_pair_error` -- **keep any finite set of irreducible parts after each factor. The mean squared error is at most `c * t ^ k`,** where `t` is the mean squared size of a factor and `c` bounds the share of each other part, for any number of factors that remain.
* `gelfand_pair_error_of_large_parts` -- if each part that is dropped has at least `d` dimensions, `c = 1 / d` will do.
* `mean_error_le_of_growth` -- **if the parts that are kept grow by a factor `α > 1`, and the parts that are dropped are larger still, the error is one part in `(α - 1) * m`,** where `m` is the number of directions kept (Example 19).
* `step_errors_of_symmetricElements` -- **the errors of the steps are uncorrelated, and their mean squares add up to the mean squared error.**
* `isGelfandDecomposition_characters` -- **a compact commutative group with any closed subgroup is a Gelfand pair, and its parts are the lines of its characters** (Example 5).
* `mean_error_le_of_symmetricElements`, `mean_error_le_of_large_parts` -- the same for any family of symmetries of any probability space, with factors of different laws and other parts in each step.
* `SymmetricElements.sampling_error`, `SymmetricElements.sampling_error_bounds` -- the baseline: estimating the same mean from `m` random inputs has a mean squared error of about `t ^ k / m`.
* `SymmetricElements.hasSum_weight`, `SymmetricElements.integral_sq_prod`, `SymmetricElements.integral_sq_prod_mul` -- the trace of the kernel: the sum of the eigenvalues, the mean squared size, and what it does to a fixed function (eq. (5) to (7)).
* `finiteDimensional_of_irreducible` -- the irreducible parts have a finite dimension, because the group is compact.
* `exists_version` -- a random element of L² has values, measurable in the draw and the input together.

## Scope

* The random functions are elements of L², so their values matter only up to null sets, and they may be unbounded and complex. For real functions the second moments are those of the note.
* Independence, invariance of the laws and a finite mean squared size are the only assumptions on the factors.
* A decomposition into parts is given, as in the definition of a Gelfand pair. That the parts are orthogonal need not be checked (`isGelfandDecomposition_of_irreducible`). That a given pair has one is a separate question. `AISafetyAtlas.Learning.SymmetricProducts` has a criterion that needs no decomposition.
* The time that a step takes is not treated.

## Provenance

This is Theorem 20 of W. Wu's note "Products of symmetric random functions" (Alignment Research Center, 2026), with its Definition 1 as the assumption. The bound `1 / d` is the one of its Example 19. The note takes the finite dimension of the parts from the Peter-Weyl theorem; here it is proved directly, by the
standard argument with the mean of a projection over the group.
-/

namespace AISafetyAtlas.Learning.GelfandPairs

open MeasureTheory ProbabilityTheory Finset
open AISafetyAtlas.Learning.CommutingKernels AISafetyAtlas.Learning.MultiplicityFree
open scoped ComplexConjugate InnerProductSpace ENNReal Topology

set_option linter.unusedSectionVars false

/-! ### Values for a random element of L² -/

section
variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]

private theorem enorm_sq_eq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {ρ : Measure α} (g : α → E) : eLpNorm g 2 ρ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ρ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (f := g) (μ := ρ) (p := 2) (by norm_num)
  simpa using this

/-- A random element of L² with finitely many values, as a function of two arguments. -/
private theorem measurable_simple (s : SimpleFunc Θ (Lp ℂ 2 π)) : Measurable fun q : Θ × X => (s q.1 : X → ℂ) q.2 := by
  classical
  have : (fun q : Θ × X => (s q.1 : X → ℂ) q.2) = fun q => ∑ c ∈ s.range, if s q.1 = c then (c : X → ℂ) q.2 else 0 := by
    funext q; rw [Finset.sum_ite_eq, if_pos (s.mem_range_self q.1)]
  rw [this]
  exact Finset.measurable_sum _ fun c _ => Measurable.ite ((s.measurableSet_fiber c).preimage measurable_fst) ((Lp.stronglyMeasurable c).measurable.comp measurable_snd) measurable_const

private theorem ae_tendsto_of_sum {u : ℕ → Θ → ℝ≥0∞} (hu : ∀ n, AEMeasurable (u n) ν) (hs : ∑' n, ∫⁻ θ, u n θ ∂ν ≠ ⊤) : ∀ᵐ θ ∂ν, Filter.Tendsto (fun n => u n θ) Filter.atTop (𝓝 0) := by
  rw [← lintegral_tsum hu] at hs
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hu) hs] with θ hθ
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hθ.ne

private theorem size (a : Lp ℂ 2 π) : ‖a‖ₑ ^ 2 = ∫⁻ x, ‖a x‖ₑ ^ 2 ∂π := by rw [Lp.enorm_def, enorm_sq_eq]

private theorem diff (a b : Lp ℂ 2 π) : ∫⁻ x, ‖a x - b x‖ₑ ^ 2 ∂π = ‖a - b‖ₑ ^ 2 := by
  rw [size]; exact lintegral_congr_ae (by filter_upwards [Lp.coeFn_sub a b] with x hx; rw [hx, Pi.sub_apply])

private theorem sq_inj {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b := (ENNReal.pow_right_strictMono two_ne_zero).injective h

private theorem simple_dist (s t : SimpleFunc Θ (Lp ℂ 2 π)) : eLpNorm (fun q : Θ × X => (s q.1 : X → ℂ) q.2 - (t q.1 : X → ℂ) q.2) 2 (ν.prod π) = eLpNorm (fun θ => s θ - t θ) 2 ν := by
  apply sq_inj
  rw [enorm_sq_eq, enorm_sq_eq, lintegral_prod (fun q : Θ × X => ‖(s q.1 : X → ℂ) q.2 - (t q.1 : X → ℂ) q.2‖ₑ ^ 2) (((measurable_simple s).sub (measurable_simple t)).enorm.pow_const 2).aemeasurable]
  exact lintegral_congr fun θ => diff (s θ) (t θ)

private theorem simple_size (s : SimpleFunc Θ (Lp ℂ 2 π)) : eLpNorm (fun q : Θ × X => (s q.1 : X → ℂ) q.2) 2 (ν.prod π) = eLpNorm (fun θ => s θ) 2 ν := by
  apply sq_inj
  rw [enorm_sq_eq, enorm_sq_eq, lintegral_prod _ ((measurable_simple s).enorm.pow_const 2).aemeasurable]
  exact lintegral_congr fun θ => (size (s θ)).symm

/-- **A random element of L² has values.** For a square integrable random element `F` of L² there is a function of the draw and the input, measurable in both together, that is a version of `F` for almost every draw. -/
public theorem exists_version {F : Θ → Lp ℂ 2 π} (hF : MemLp F 2 ν) :
    ∃ f : Θ → X → ℂ, Measurable (Function.uncurry f) ∧ MemLp (Function.uncurry f) 2 (ν.prod π) ∧ ∀ᵐ θ ∂ν, f θ =ᵐ[π] F θ := by
  have ε0 (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (by simp)
  choose s hs s2 using fun n => hF.exists_simpleFunc_eLpNorm_sub_lt (by norm_num) (ε0 n)
  let g : ℕ → Θ × X → ℂ := fun n q => (s n q.1 : X → ℂ) q.2
  have mg (n) : Measurable (g n) := measurable_simple (s n)
  have g2 (n) : MemLp (g n) 2 (ν.prod π) := ⟨(mg n).aestronglyMeasurable, by rw [simple_size (s n)]; exact (s2 n).2⟩
  have dist_g (n m) : eLpNorm (g n - g m) 2 (ν.prod π) = eLpNorm (⇑(s n) - ⇑(s m)) 2 ν := simple_dist (s n) (s m)
  have near (n m) : eLpNorm (⇑(s n) - ⇑(s m)) 2 ν ≤ 2⁻¹ ^ n + 2⁻¹ ^ m := by
    have e : (⇑(s n) - ⇑(s m) : Θ → Lp ℂ 2 π) = (F - ⇑(s m)) - (F - ⇑(s n)) := by abel
    rw [e, add_comm]
    exact (eLpNorm_sub_le (hF.1.sub (s2 m).1) (hF.1.sub (s2 n).1) (by norm_num)).trans (add_le_add (hs m).le (hs n).le)
  -- the limit
  have cau : CauchySeq fun n => (g2 n).toLp (g n) := by
    refine cauchySeq_of_le_geometric (2⁻¹ : ℝ) 2 (by norm_num) fun n => ?_
    rw [Lp.dist_def]
    have ae : eLpNorm (⇑((g2 n).toLp (g n)) - ⇑((g2 (n + 1)).toLp (g (n + 1)))) 2 (ν.prod π) = eLpNorm (g n - g (n + 1)) 2 (ν.prod π) := eLpNorm_congr_ae ((g2 n).coeFn_toLp.sub (g2 (n + 1)).coeFn_toLp)
    rw [ae, dist_g]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((near n (n + 1)).trans ?_)
    have : (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≤ 2⁻¹ ^ n := pow_le_pow_right_of_le_one' (by simp) (Nat.le_succ n)
    refine (add_le_add_right this _).trans (le_of_eq ?_)
    rw [← two_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete cau
  have mu := (Lp.stronglyMeasurable u).measurable
  -- along a fast subsequence both limits hold for almost every draw
  have lim : Filter.Tendsto (fun n => eLpNorm (⇑u - g n) 2 (ν.prod π)) Filter.atTop (𝓝 0) := by
    have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hu
    refine this.congr fun n => ?_
    rw [eLpNorm_sub_comm]
    exact eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub (g2 n).coeFn_toLp)
  obtain ⟨σ, σm, hσ⟩ := Filter.extraction_forall_of_eventually' fun k : ℕ => ENNReal.tendsto_atTop_zero.1 lim (2⁻¹ ^ k) (pos_iff_ne_zero.2 (ε0 k))
  have geo : ∑' n : ℕ, ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2 ≠ ⊤ := by
    have : ∑' n : ℕ, ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2 ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.tsum_le_tsum fun n => by
      rw [pow_two]; exact mul_le_of_le_one_left' (pow_le_one' (by simp) n)
    refine ne_top_of_le_ne_top ?_ this
    rw [ENNReal.tsum_geometric]; simp
  have a1 := ae_tendsto_of_sum (ν := ν) (u := fun n θ => ∫⁻ x, ‖u (θ, x) - g (σ n) (θ, x)‖ₑ ^ 2 ∂π) (fun n => ((mu.sub (mg _)).enorm.pow_const 2).lintegral_prod_right'.aemeasurable) (ne_top_of_le_ne_top geo (ENNReal.tsum_le_tsum fun n => by
    rw [← lintegral_prod (fun q => ‖u q - g (σ n) q‖ₑ ^ 2) ((mu.sub (mg _)).enorm.pow_const 2).aemeasurable, ← enorm_sq_eq (fun q => u q - g (σ n) q)]
    have := hσ n
    exact pow_le_pow_left' (this : eLpNorm (fun q => u q - g (σ n) q) 2 (ν.prod π) ≤ _) 2))
  have a2 := ae_tendsto_of_sum (ν := ν) (u := fun n θ => ‖F θ - s (σ n) θ‖ₑ ^ 2) (fun n => (hF.1.sub (s2 _).1).enorm.pow_const 2) (ne_top_of_le_ne_top geo (ENNReal.tsum_le_tsum fun n => by
    rw [← enorm_sq_eq (fun θ => F θ - s (σ n) θ)]
    exact pow_le_pow_left' ((hs _).le.trans (pow_le_pow_right_of_le_one' (by simp) (σm.id_le n))) 2))
  refine ⟨fun θ x => u (θ, x), mu, Lp.memLp u, ?_⟩
  filter_upwards [a1, a2] with θ h1 h2
  have mθ : Measurable fun x => u (θ, x) := mu.comp measurable_prodMk_left
  have z : ∫⁻ x, ‖u (θ, x) - F θ x‖ₑ ^ 2 ∂π = 0 := by
    have b (n) : ∫⁻ x, ‖u (θ, x) - F θ x‖ₑ ^ 2 ∂π ≤ 2 * (∫⁻ x, ‖u (θ, x) - g (σ n) (θ, x)‖ₑ ^ 2 ∂π + ‖F θ - s (σ n) θ‖ₑ ^ 2) := by
      rw [← diff, ← lintegral_add_left (f := fun x => ‖u (θ, x) - g (σ n) (θ, x)‖ₑ ^ 2) ((mθ.sub ((mg _).comp measurable_prodMk_left)).enorm.pow_const 2), ← lintegral_const_mul' _ _ (by norm_num)]
      refine lintegral_mono fun x => ?_
      have t : ‖u (θ, x) - F θ x‖ₑ ≤ ‖u (θ, x) - g (σ n) (θ, x)‖ₑ + ‖F θ x - s (σ n) θ x‖ₑ := by
        have : u (θ, x) - F θ x = (u (θ, x) - g (σ n) (θ, x)) - (F θ x - s (σ n) θ x) := by simp only [g]; ring
        rw [this]; exact enorm_sub_le
      refine (pow_le_pow_left' t 2).trans ?_
      have := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖u (θ, x) - g (σ n) (θ, x)‖ₑ ‖F θ x - s (σ n) θ x‖ₑ (p := 2) (by norm_num)
      norm_num at this
      exact this
    have := ENNReal.Tendsto.const_mul (a := 2) (h1.add h2) (Or.inr (by norm_num))
    rw [add_zero, mul_zero] at this
    exact le_antisymm (ge_of_tendsto' this b) zero_le
  have mF := (Lp.stronglyMeasurable (F θ)).measurable
  rw [lintegral_eq_zero_iff (f := fun x => ‖u (θ, x) - F θ x‖ₑ ^ 2) ((mθ.sub mF).enorm.pow_const 2)] at z
  filter_upwards [z] with x hx
  simpa [sub_eq_zero] using hx

end

/-! ### Random elements of L² -/

section
variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {G ι : Type*} {φ : G → X → X} {V : ι → Submodule ℂ (Lp ℂ 2 π)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace (Lp ℂ 2 π)] [BorelSpace (Lp ℂ 2 π)] {F : ℕ → Ω → Lp ℂ 2 π}

/-- **Independent random elements of L², whose laws are symmetric.** They are square integrable, so the mean of the squared size is finite. -/
public structure SymmetricElements (μ : Measure Ω) (F : ℕ → Ω → Lp ℂ 2 π) (hφ : ∀ a, MeasurePreserving (φ a) π π) : Prop where
  meas : ∀ i, Measurable (F i)
  indep : iIndepFun F μ
  memLp : ∀ i, MemLp (F i) 2 μ
  law : ∀ i a, (μ.map (F i)).map (moves hφ a) = μ.map (F i)

private theorem memLp_id {F : Ω → Lp ℂ 2 π} (mF : Measurable F) (F2 : MemLp F 2 μ) : MemLp id 2 (μ.map F) := by
  obtain ⟨t, ts, ht⟩ := (aestronglyMeasurable_iff_aemeasurable_separable.1 F2.1).2
  have sm : AEStronglyMeasurable (id : Lp ℂ 2 π → Lp ℂ 2 π) (μ.map F) := by
    refine aestronglyMeasurable_iff_aemeasurable_separable.2 ⟨aemeasurable_id, closure t, ts.closure, ?_⟩
    exact (ae_map_iff (p := fun x => x ∈ closure t) mF.aemeasurable isClosed_closure.measurableSet).2 (by filter_upwards [ht] with ω hω using subset_closure hω)
  exact (memLp_map_measure_iff sm mF.aemeasurable).2 F2

/-- Values for all factors: the random elements become random functions with symmetric second moments. -/
private theorem SymmetricElements.exists_factors {hφ : ∀ a, MeasurePreserving (φ a) π π} (h : SymmetricElements μ F hφ) :
    ∃ f : ℕ → Lp ℂ 2 π → X → ℂ, InvariantFactors μ f F φ π (fun i => ∫ ω, ‖F i ω‖ ^ 2 ∂μ) ∧ (∀ᵐ ω ∂μ, ∀ i, f i (F i ω) =ᵐ[π] F i ω) ∧ ∀ i j, μ.map (F i) = μ.map (F j) → f i = f j := by
  have pm (i) : IsProbabilityMeasure (μ.map (F i)) := Measure.isProbabilityMeasure_map (h.meas i).aemeasurable
  have ex (ν : {ν : Measure (Lp ℂ 2 π) // IsProbabilityMeasure ν ∧ MemLp id 2 ν}) : ∃ f : Lp ℂ 2 π → X → ℂ, Measurable (Function.uncurry f) ∧ MemLp (Function.uncurry f) 2 (ν.1.prod π) ∧ ∀ᵐ θ ∂ν.1, f θ =ᵐ[π] θ := by
    have := ν.2.1
    exact exists_version ν.2.2
  choose f' m' l' v' using ex
  let N (i : ℕ) : {ν : Measure (Lp ℂ 2 π) // IsProbabilityMeasure ν ∧ MemLp id 2 ν} := ⟨μ.map (F i), pm i, memLp_id (h.meas i) (h.memLp i)⟩
  let f : ℕ → Lp ℂ 2 π → X → ℂ := fun i => f' (N i)
  have mf (i) : Measurable (Function.uncurry (f i)) := m' (N i)
  have vf (i) : ∀ᵐ θ ∂μ.map (F i), f i θ =ᵐ[π] θ := v' (N i)
  have mp (i) : MeasurePreserving (fun q : Ω × X => (F i q.1, q.2)) (μ.prod π) ((μ.map (F i)).prod π) := (h.meas i).measurePreserving μ |>.prod (MeasurePreserving.id π)
  have vF (i) : ∀ᵐ ω ∂μ, f i (F i ω) =ᵐ[π] F i ω := ae_of_ae_map (h.meas i).aemeasurable (vf i)
  have F2 (i) : MemLp (fun q : Ω × X => f i (F i q.1) q.2) 2 (μ.prod π) := (l' (N i)).comp_measurePreserving (mp i)
  -- a symmetry moves the values
  have mv (i a) : ∀ᵐ x ∂π, ∀ᵐ θ ∂μ.map (F i), f i θ (φ a x) = f i (moves hφ a θ) x := by
    have mU : Measurable (moves hφ a) := (moves hφ a).continuous.measurable
    have ms : MeasurableSet {q : Lp ℂ 2 π × X | f i q.1 (φ a q.2) = f i (moves hφ a q.1) q.2} :=
      measurableSet_eq_fun ((mf i).comp (measurable_fst.prodMk ((hφ a).measurable.comp measurable_snd))) ((mf i).comp ((mU.comp measurable_fst).prodMk measurable_snd))
    have st : ∀ᵐ θ ∂μ.map (F i), ∀ᵐ x ∂π, f i θ (φ a x) = f i (moves hφ a θ) x := by
      have qm : MeasurePreserving (moves hφ a) (μ.map (F i)) (μ.map (F i)) := ⟨mU, h.law i a⟩
      filter_upwards [vf i, qm.quasiMeasurePreserving.ae (vf i)] with θ h1 h2
      filter_upwards [(hφ a).quasiMeasurePreserving.ae h1, h2, Lp.coeFn_compMeasurePreserving θ (hφ a)] with x k1 k2 k3
      rw [k1, k2]; exact k3.symm
    have := (Measure.ae_prod_iff_ae_ae ms).2 st
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae this)
  have mx (i x) : Measurable fun θ => f i θ x := (mf i).comp measurable_prodMk_right
  have cj {g : Lp ℂ 2 π → ℂ} (hg : Measurable g) : Measurable fun θ => conj (g θ) := RCLike.continuous_conj.measurable.comp hg
  refine ⟨f, ⟨mf, h.meas, h.indep, F2, fun i => ?_, fun i a => ?_, fun i a => ?_⟩, ae_all_iff.2 vF, fun i j hij => ?_⟩
  · rw [integral_prod _ (F2 i).norm.integrable_sq]
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [vF i] with ω hω
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hω] with x hx
    simp only [hx, inner_self_eq_norm_sq]
  · have K (x y) : secondMoment μ (fun ω => f i (F i ω)) x y = ∫ θ, conj (f i θ x) * f i θ y ∂μ.map (F i) :=
      (integral_map (h.meas i).aemeasurable ((cj (mx i x)).mul (mx i y)).aestronglyMeasurable).symm
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (mv i a), Measure.quasiMeasurePreserving_snd.ae (mv i a)] with q h1 h2
    rw [K, K]
    conv_rhs => rw [← h.law i a, integral_map (f := fun θ => conj (f i θ q.1) * f i θ q.2) (moves hφ a).continuous.measurable.aemeasurable ((cj (mx i q.1)).mul (mx i q.2)).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with θ k1 k2
    rw [k1, k2]
  · have K (x) : ∫⁻ ω, ‖f i (F i ω) x‖ₑ ^ 2 ∂μ = ∫⁻ θ, ‖f i θ x‖ₑ ^ 2 ∂μ.map (F i) := (lintegral_map ((mx i x).enorm.pow_const 2) (h.meas i)).symm
    filter_upwards [mv i a] with x h1
    rw [K, K]
    conv_rhs => rw [← h.law i a, lintegral_map ((mx i x).enorm.pow_const 2) (moves hφ a).continuous.measurable]
    refine lintegral_congr_ae ?_
    filter_upwards [h1] with θ k1
    rw [k1]
  · have : N i = N j := Subtype.ext hij
    simp only [f, this]

/-- The estimate for elements of L² is the estimate for their values. -/
private theorem error_eq {f : ℕ → Lp ℂ 2 π → X → ℂ} {ω : Ω} (hω : ∀ i, f i (F i ω) =ᵐ[π] F i ω) {r : ℕ → ℕ} (e : ∀ i, Fin (r i) → X → ℂ) (v : X → ℂ) (k : ℕ) :
    ∫ x, (∏ i ∈ range k, f i (F i ω) x) * v x ∂π - ∫ x, projectedState π (fun i => f i (F i ω)) e v k x ∂π = ∫ x, (∏ i ∈ range k, F i ω x) * v x ∂π - ∫ x, projectedState π (fun i => F i ω) e v k x ∂π := by
  congr 1
  · exact integral_congr_ae (by filter_upwards [ae_all_iff.2 hω] with x hx; rw [prod_congr rfl fun i _ => hx i])
  · exact integral_congr_ae (projectedState_congr k (fun i _ => hω i) (fun _ _ _ => .rfl) .rfl)

private theorem inner_eq_of {f : ℕ → Lp ℂ 2 π → X → ℂ} {ω : Ω} (hω : ∀ i, f i (F i ω) =ᵐ[π] F i ω) (g : X → ℂ) (o n : ℕ) : ∫ x, (∏ j ∈ range n, f (o + j) (F (o + j) ω) x) * g x ∂π = ∫ x, (∏ j ∈ range n, F (o + j) ω x) * g x ∂π :=
  integral_congr_ae (by filter_upwards [ae_all_iff.2 hω] with x hx; rw [prod_congr rfl fun j _ => hx (o + j)])

variable [∀ i, FiniteDimensional ℂ (V i)]

/-- **Products of random elements of L².** The factors are independent and may have different laws, each of which is symmetric. For each step any finite set of parts is kept. If each other part weighs at most a share `c` in the steps that remain, the mean squared error is at most the share `c` of the scale,
for any number of steps. -/
public theorem mean_error_le_of_symmetricElements {hφ : ∀ a, MeasurePreserving (φ a) π π} (h : SymmetricElements μ F hφ) (hV : IsMultiplicityFree (moves hφ) V) {c : ℝ} (c0 : 0 ≤ c) (k : ℕ) (S : ℕ → Finset ι) {r : ℕ → ℕ}
    (e : ∀ i, OrthonormalBasis (Fin (r i)) ℂ ((S i).sup V : Submodule ℂ (Lp ℂ 2 π)))
    (small : ∀ i < k, ∀ l ∉ S i, ∀ g ∈ V l, ∫ ω, ‖∫ x, (∏ j ∈ range (k - (i + 1)), F (i + 1 + j) ω x) * g x ∂π‖ ^ 2 ∂μ ≤ c * (∏ j ∈ range (k - (i + 1)), ∫ ω, ‖F (i + 1 + j) ω‖ ^ 2 ∂μ) * ‖g‖ ^ 2)
    {v : X → ℂ} (v2 : MemLp v 2 π) :
    ∫ ω, ‖∫ x, (∏ i ∈ range k, F i ω x) * v x ∂π - ∫ x, projectedState π (fun i => F i ω) (fun i j => ((e i j : Lp ℂ 2 π) : X → ℂ)) v k x ∂π‖ ^ 2 ∂μ ≤ c * (∏ i ∈ range k, ∫ ω, ‖F i ω‖ ^ 2 ∂μ) * ∫ x, ‖v x‖ ^ 2 ∂π := by
  obtain ⟨f, hf, vf, -⟩ := h.exists_factors
  refine (le_of_eq (integral_congr_ae ?_)).trans (mean_error_le_of_multiplicityFree hf hφ hV c0 k S e (fun i hi l hl g hg => (le_of_eq (integral_congr_ae ?_)).trans (small i hi l hl g hg)) v2)
  · filter_upwards [vf] with ω hω
    rw [error_eq hω]
  · filter_upwards [vf] with ω hω
    rw [inner_eq_of hω]

/-- **The errors of the steps are uncorrelated and add up,** for random elements of L² with symmetric laws and any choice of the parts to keep. This is section 2.3 of the note, for any probability space with symmetries. -/
public theorem step_errors_of_symmetricElements {hφ : ∀ a, MeasurePreserving (φ a) π π} (h : SymmetricElements μ F hφ) (hV : IsMultiplicityFree (moves hφ) V) (k : ℕ) (S : ℕ → Finset ι) {r : ℕ → ℕ}
    (e : ∀ i, OrthonormalBasis (Fin (r i)) ℂ ((S i).sup V : Submodule ℂ (Lp ℂ 2 π))) {v : X → ℂ} (v2 : MemLp v 2 π) :
    let ε := fun i ω => stepError π (fun i => F i ω) (fun i j => ((e i j : Lp ℂ 2 π) : X → ℂ)) v k i
    (∀ i < k, ∀ j < k, i ≠ j → ∫ ω, conj (ε i ω) * ε j ω ∂μ = 0) ∧
    ∫ ω, ‖∫ x, (∏ i ∈ range k, F i ω x) * v x ∂π - ∫ x, projectedState π (fun i => F i ω) (fun i j => ((e i j : Lp ℂ 2 π) : X → ℂ)) v k x ∂π‖ ^ 2 ∂μ = ∑ i ∈ range k, ∫ ω, ‖ε i ω‖ ^ 2 ∂μ := by
  intro ε
  obtain ⟨f, hf, vf, -⟩ := h.exists_factors
  obtain ⟨h1, h2⟩ := step_errors_of_multiplicityFree hf hφ hV k S e v2
  have q : ∀ᵐ ω ∂μ, ∀ i, ε i ω = stepError π (fun i => f i (F i ω)) (fun i j => ((e i j : Lp ℂ 2 π) : X → ℂ)) v k i := by
    filter_upwards [vf] with ω hω i using (stepError_congr k i hω (fun _ _ => .rfl) .rfl).symm
  refine ⟨fun i hi j hj ne => ?_, ?_⟩
  · rw [← h1 i hi j hj ne]
    exact integral_congr_ae (by filter_upwards [q] with ω hω; rw [hω, hω])
  · refine Eq.trans (integral_congr_ae ?_) (h2.trans (sum_congr rfl fun i _ => integral_congr_ae ?_))
    · filter_upwards [vf] with ω hω
      rw [error_eq hω]
    · filter_upwards [q] with ω hω
      rw [hω]

/-- The same with a bound that can be read off the parts: each part that is dropped has at least `d` dimensions. -/
public theorem mean_error_le_of_large_parts {hφ : ∀ a, MeasurePreserving (φ a) π π} (h : SymmetricElements μ F hφ) (hV : IsMultiplicityFree (moves hφ) V) {d : ℕ} (d0 : 0 < d) (k : ℕ) (S : ℕ → Finset ι) (large : ∀ i < k, ∀ l ∉ S i, d ≤ Module.finrank ℂ (V l)) {r : ℕ → ℕ}
    (e : ∀ i, OrthonormalBasis (Fin (r i)) ℂ ((S i).sup V : Submodule ℂ (Lp ℂ 2 π))) {v : X → ℂ} (v2 : MemLp v 2 π) :
    ∫ ω, ‖∫ x, (∏ i ∈ range k, F i ω x) * v x ∂π - ∫ x, projectedState π (fun i => F i ω) (fun i j => ((e i j : Lp ℂ 2 π) : X → ℂ)) v k x ∂π‖ ^ 2 ∂μ ≤ 1 / d * (∏ i ∈ range k, ∫ ω, ‖F i ω‖ ^ 2 ∂μ) * ∫ x, ‖v x‖ ^ 2 ∂π := by
  obtain ⟨f, hf, vf, -⟩ := h.exists_factors
  refine (le_of_eq (integral_congr_ae ?_)).trans (mean_error_le_of_finrank hf hφ hV d0 k S large e v2)
  filter_upwards [vf] with ω hω
  rw [error_eq hω]

/-- **If the parts grow, the error is one over the number of directions** (Example 19 of the note). List `D + 1` parts `o 0, …, o D`, each with at least `α > 1` times as many dimensions as the one before, and keep a set `S` of parts, usually these; the listed parts have `m` dimensions together. If each part outside `S` has at least `α` times as many dimensions as `o D`, the mean squared error is at most one part in `(α - 1) * m` of the scale. The parts need not be numbered by all of `ℕ`, so a decomposition into finitely many parts, as for the cube in section 2.5 of the note, is covered. -/
public theorem mean_error_le_of_growth {hφ : ∀ a, MeasurePreserving (φ a) π π} (h : SymmetricElements μ F hφ) (hV : IsMultiplicityFree (moves hφ) V) (k D : ℕ) (o : ℕ → ι) (S : Finset ι) {α : ℝ} (hα : 1 < α)
    (grow : ∀ d < D, α * Module.finrank ℂ (V (o d)) ≤ Module.finrank ℂ (V (o (d + 1)))) (rest : ∀ l ∉ S, α * Module.finrank ℂ (V (o D)) ≤ Module.finrank ℂ (V l)) {r : ℕ → ℕ}
    (e : ∀ i, OrthonormalBasis (Fin (r i)) ℂ (S.sup V : Submodule ℂ (Lp ℂ 2 π))) {v : X → ℂ} (v2 : MemLp v 2 π) :
    ∫ ω, ‖∫ x, (∏ i ∈ range k, F i ω x) * v x ∂π - ∫ x, projectedState π (fun i => F i ω) (fun i j => ((e i j : Lp ℂ 2 π) : X → ℂ)) v k x ∂π‖ ^ 2 ∂μ ≤
      1 / ((α - 1) * ∑ d ∈ range (D + 1), Module.finrank ℂ (V (o d))) * (∏ i ∈ range k, ∫ ω, ‖F i ω‖ ^ 2 ∂μ) * ∫ x, ‖v x‖ ^ 2 ∂π := by
  let n : ℕ → ℝ := fun d => Module.finrank ℂ (V (o d))
  have pos (d) : 0 < n d := by
    have : Nontrivial (V (o d)) := Submodule.nontrivial_iff_ne_bot.2 (hV.ne_bot _)
    simp only [n]; exact_mod_cast Module.finrank_pos (R := ℂ) (M := V (o d))
  have sum (j : ℕ) (hj : j ≤ D) : (α - 1) * ∑ d ∈ range (j + 1), n d ≤ α * n j := by
    induction j with
    | zero => simp only [zero_add, range_one, sum_singleton]; linarith [pos 0]
    | succ j ih =>
      rw [sum_range_succ, mul_add]
      have := grow j (by omega)
      have := ih (by omega)
      simp only [n] at *; nlinarith
  set N := ⌈α * n D⌉₊ with hN
  have N0 : 0 < N := Nat.ceil_pos.2 (mul_pos (by linarith) (pos D))
  have b0 (i) : 0 ≤ ∫ ω, ‖F i ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine (mean_error_le_of_large_parts h hV N0 k (fun _ => S) (fun i _ l hl => Nat.ceil_le.2 (rest l hl)) e v2).trans ?_
  have s0 : (0 : ℝ) < ∑ d ∈ range (D + 1), n d := sum_pos (fun d _ => pos d) ⟨0, by simp⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => b0 i)) (integral_nonneg fun _ => sq_nonneg _)
  push_cast
  exact one_div_le_one_div_of_le (mul_pos (sub_pos.2 hα) s0) ((sum D le_rfl).trans (Nat.le_ceil _))

/-- A part with many dimensions has a small share, for any number of factors. -/
public theorem SymmetricElements.share_le {hφ : ∀ a, MeasurePreserving (φ a) π π} (h : SymmetricElements μ F hφ) (hV : IsMultiplicityFree (moves hφ) V) (n : ℕ) {l : ι} {g : Lp ℂ 2 π} (hg : g ∈ V l) :
    ∫ ω, ‖∫ x, (∏ j ∈ range n, F j ω x) * g x ∂π‖ ^ 2 ∂μ ≤ 1 / Module.finrank ℂ (V l) * (∏ j ∈ range n, ∫ ω, ‖F j ω‖ ^ 2 ∂μ) * ‖g‖ ^ 2 := by
  obtain ⟨f, hf, vf, -⟩ := h.exists_factors
  have := share_le_of_finrank hf hφ hV 0 n hg
  simp only [zero_add] at this
  refine (le_of_eq (integral_congr_ae ?_)).trans this
  filter_upwards [vf] with ω hω
  have e := inner_eq_of hω g 0 n
  simp only [zero_add] at e
  rw [e]

/-- **The size of a product with a fixed function** (eq. (7) of the note, for any number of factors). For random elements of L² with symmetric laws and any square integrable `g`, the mean squared size of the product of the first `k` with `g`
is the product of their mean squared sizes and the squared size of `g`. -/
public theorem SymmetricElements.integral_sq_prod_mul {hφ : ∀ a, MeasurePreserving (φ a) π π} (h : SymmetricElements μ F hφ) (hV : IsMultiplicityFree (moves hφ) V) (k : ℕ) {g : X → ℂ} (hg : MemLp g 2 π) :
    ∫ ω, ∫ x, ‖(∏ i ∈ range k, F i ω x) * g x‖ ^ 2 ∂π ∂μ = (∏ i ∈ range k, ∫ ω, ‖F i ω‖ ^ 2 ∂μ) * ∫ x, ‖g x‖ ^ 2 ∂π := by
  obtain ⟨f, hf, vf, -⟩ := h.exists_factors
  obtain ⟨M, P⟩ := MultiplicityFree.integral_sq_prod_mul hf hφ hV k hg
  have size (i) : ∫ q, ‖f i (F i q.1) q.2‖ ^ 2 ∂μ.prod π = ∫ ω, ‖F i ω‖ ^ 2 ∂μ := by
    rw [integral_prod _ (hf.memLp i).norm.integrable_sq]
    refine integral_congr_ae ?_
    filter_upwards [vf] with ω hω
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hω i] with x hx
    simp only [hx, inner_self_eq_norm_sq]
  rw [← prod_congr rfl fun i _ => size i, ← P, integral_prod _ M.norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [vf] with ω hω
  exact integral_congr_ae (by filter_upwards [ae_all_iff.2 hω] with x hx; rw [prod_congr rfl fun i _ => hx i])

/-- **The trace of the kernel of a product is the product of the traces** (eq. (6) of the note). For random elements of L² with symmetric laws, the mean
squared size of the product of the first `k` is the product of their mean squared sizes; with one law it is the `k`-th power of one, `(tr K)^k`. -/
public theorem SymmetricElements.integral_sq_prod {hφ : ∀ a, MeasurePreserving (φ a) π π} (h : SymmetricElements μ F hφ) (hV : IsMultiplicityFree (moves hφ) V) (k : ℕ) :
    ∫ ω, ∫ x, ‖∏ i ∈ range k, F i ω x‖ ^ 2 ∂π ∂μ = ∏ i ∈ range k, ∫ ω, ‖F i ω‖ ^ 2 ∂μ := by
  simpa using h.integral_sq_prod_mul hV k (memLp_const (1 : ℂ))

/-- **The trace is the sum of the eigenvalues, each as often as its part has dimensions** (eq. (5) of the note, for any number of factors). The number `c l` is the weight that the product of the first `k` gives to each direction of the part `l`, per squared length;
the sum of `c l` times the dimension of the part is the product of the mean squared sizes. -/
public theorem SymmetricElements.hasSum_weight [Countable ι] {hφ : ∀ a, MeasurePreserving (φ a) π π} (h : SymmetricElements μ F hφ) (hV : IsMultiplicityFree (moves hφ) V) (k : ℕ) :
    ∃ c : ι → ℝ, (∀ l, ∀ u ∈ V l, ∫ ω, ‖∫ x, (∏ j ∈ range k, F j ω x) * u x ∂π‖ ^ 2 ∂μ = c l * ‖u‖ ^ 2) ∧
      HasSum (fun l => c l * Module.finrank ℂ (V l)) (∏ i ∈ range k, ∫ ω, ‖F i ω‖ ^ 2 ∂μ) := by
  obtain ⟨f, hf, vf, -⟩ := h.exists_factors
  obtain ⟨c, hc, sum⟩ := MultiplicityFree.hasSum_weight hf hφ hV k
  refine ⟨c, fun l u hu => (integral_congr_ae ?_).trans (hc l u hu), ?_⟩
  · filter_upwards [vf] with ω hω
    have e := inner_eq_of hω u 0 k
    simp only [zero_add] at e
    rw [e]
  · have M := (MultiplicityFree.integral_sq_prod hf hφ hV k).1
    rw [integral_prod _ M.norm.integrable_sq] at sum
    rw [← h.integral_sq_prod hV k]
    convert sum using 1
    refine integral_congr_ae ?_
    filter_upwards [vf] with ω hω
    exact integral_congr_ae (by filter_upwards [ae_all_iff.2 hω] with x hx; rw [prod_congr rfl fun i _ => hx i])

/-- **The error of sampling a product** (p. 10 of the note). The mean of the product of the first `k` random elements is estimated from `m` random inputs, which are independent in pairs. The mean squared error is the product of the mean squared sizes, less the mean square of the true mean, divided by `m`.
So it is at most `(tr K)^k / m` for one law, and at least `1 - r` of that if the mean square of the true mean is at most `r` of the mean squared size. -/
public theorem SymmetricElements.sampling_error {hφ : ∀ a, MeasurePreserving (φ a) π π} (h : SymmetricElements μ F hφ) (hV : IsMultiplicityFree (moves hφ) V) (k : ℕ) {S : Type*} [MeasurableSpace S] {σ : Measure S} [IsProbabilityMeasure σ] {m : ℕ} (hm : m ≠ 0) {x : Fin m → S → X}
    (hx : ∀ j, MeasurePreserving (x j) σ π) (hind : Pairwise fun i j => IndepFun (x i) (x j) σ) :
    ∫ ω, ∫ s, ‖(m : ℝ)⁻¹ • ∑ j, ∏ i ∈ range k, F i ω (x j s) - ∫ y, ∏ i ∈ range k, F i ω y ∂π‖ ^ 2 ∂σ ∂μ = (∏ i ∈ range k, ∫ ω, ‖F i ω‖ ^ 2 ∂μ - ∫ ω, ‖∫ y, ∏ i ∈ range k, F i ω y ∂π‖ ^ 2 ∂μ) / m := by
  obtain ⟨f, hf, vf, -⟩ := h.exists_factors
  have M := (MultiplicityFree.integral_sq_prod hf hφ hV k).1
  have e := SamplingError.mean_sampling_error hm hx hind (G := fun ω y => ∏ i ∈ range k, f i (F i ω) y) M
  have pt : ∀ᵐ ω ∂μ, (fun y => ∏ i ∈ range k, f i (F i ω) y) =ᵐ[π] fun y => ∏ i ∈ range k, F i ω y := by
    filter_upwards [vf] with ω hω
    filter_upwards [ae_all_iff.2 hω] with y hy using prod_congr rfl fun i _ => hy i
  have mean : ∀ᵐ ω ∂μ, ∫ y, ∏ i ∈ range k, f i (F i ω) y ∂π = ∫ y, ∏ i ∈ range k, F i ω y ∂π := by filter_upwards [pt] with ω hω using integral_congr_ae hω
  rw [← h.integral_sq_prod hV k]
  convert e using 1
  · refine integral_congr_ae ?_
    filter_upwards [pt, mean] with ω h1 h2
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun j => (hx j).quasiMeasurePreserving.ae h1] with s hs
    simp only [h2, hs]
  · congr 2
    · refine integral_congr_ae ?_
      filter_upwards [pt] with ω h1
      exact integral_congr_ae (by filter_upwards [h1] with y hy; rw [hy])
    · exact integral_congr_ae (by filter_upwards [mean] with ω h2; rw [h2])

/-- **Sampling a product costs about `(tr K)^k / m`.** The two bounds that go with `SymmetricElements.sampling_error`. -/
public theorem SymmetricElements.sampling_error_bounds {hφ : ∀ a, MeasurePreserving (φ a) π π} (h : SymmetricElements μ F hφ) (hV : IsMultiplicityFree (moves hφ) V) (k : ℕ) {S : Type*} [MeasurableSpace S] {σ : Measure S} [IsProbabilityMeasure σ] {m : ℕ} (hm : m ≠ 0) {x : Fin m → S → X}
    (hx : ∀ j, MeasurePreserving (x j) σ π) (hind : Pairwise fun i j => IndepFun (x i) (x j) σ) {r : ℝ} (hr : ∫ ω, ‖∫ y, ∏ i ∈ range k, F i ω y ∂π‖ ^ 2 ∂μ ≤ r * ∏ i ∈ range k, ∫ ω, ‖F i ω‖ ^ 2 ∂μ) :
    (1 - r) * ((∏ i ∈ range k, ∫ ω, ‖F i ω‖ ^ 2 ∂μ) / m) ≤ ∫ ω, ∫ s, ‖(m : ℝ)⁻¹ • ∑ j, ∏ i ∈ range k, F i ω (x j s) - ∫ y, ∏ i ∈ range k, F i ω y ∂π‖ ^ 2 ∂σ ∂μ ∧
      ∫ ω, ∫ s, ‖(m : ℝ)⁻¹ • ∑ j, ∏ i ∈ range k, F i ω (x j s) - ∫ y, ∏ i ∈ range k, F i ω y ∂π‖ ^ 2 ∂σ ∂μ ≤ (∏ i ∈ range k, ∫ ω, ‖F i ω‖ ^ 2 ∂μ) / m := by
  rw [h.sampling_error hV k hm hx hind, ← mul_div_assoc]
  have p : 0 ≤ ∫ ω, ‖∫ y, ∏ i ∈ range k, F i ω y ∂π‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  constructor <;> gcongr <;> linarith

/-- **All directions of a part weigh the same.** The number `c` is the note's `λ_l` for `n` factors: the mean squared inner product of the product of the
factors `o, …, o + n - 1` with a direction of the part, per squared length. -/
public theorem SymmetricElements.exists_weight {hφ : ∀ a, MeasurePreserving (φ a) π π} (h : SymmetricElements μ F hφ) (hV : IsMultiplicityFree (moves hφ) V) (o n : ℕ) (l : ι) :
    ∃ c : ℝ, ∀ u ∈ V l, ∫ ω, ‖∫ x, (∏ j ∈ range n, F (o + j) ω x) * u x ∂π‖ ^ 2 ∂μ = c * ‖u‖ ^ 2 := by
  obtain ⟨f, hf, vf, -⟩ := h.exists_factors
  obtain ⟨c, hc⟩ := MultiplicityFree.exists_weight hf hφ hV o n l
  refine ⟨c, fun u hu => (integral_congr_ae ?_).trans (hc u hu)⟩
  filter_upwards [vf] with ω hω
  rw [inner_eq_of hω]

/-- **Parts that weigh no more than the kept ones have a share of at most one over the kept dimensions** (Example 18 of the note). List distinct parts
`p 0, …, p D` with `m` dimensions together. If a direction `g` weighs, per squared length, at most what each unit direction of the listed parts weighs in the
factors `o, …, o + n - 1`, then `m` times its weight is at most the product of the mean squared sizes times `‖g‖²`. -/
public theorem SymmetricElements.share_le_of_decreasing {hφ : ∀ a, MeasurePreserving (φ a) π π} (h : SymmetricElements μ F hφ) (hV : IsMultiplicityFree (moves hφ) V) (o n D : ℕ)
    (p : Fin (D + 1) → ι) (hp : Function.Injective p) {g : Lp ℂ 2 π}
    (dec : ∀ d, ∀ u ∈ V (p d), ‖u‖ = 1 → ∫ ω, ‖∫ x, (∏ j ∈ range n, F (o + j) ω x) * g x ∂π‖ ^ 2 ∂μ ≤ (∫ ω, ‖∫ x, (∏ j ∈ range n, F (o + j) ω x) * u x ∂π‖ ^ 2 ∂μ) * ‖g‖ ^ 2) :
    (∑ d, (Module.finrank ℂ (V (p d)) : ℝ)) * ∫ ω, ‖∫ x, (∏ j ∈ range n, F (o + j) ω x) * g x ∂π‖ ^ 2 ∂μ ≤ (∏ j ∈ range n, ∫ ω, ‖F (o + j) ω‖ ^ 2 ∂μ) * ‖g‖ ^ 2 := by
  obtain ⟨f, hf, vf, -⟩ := h.exists_factors
  have W (u : Lp ℂ 2 π) : ∫ ω, ‖∫ x, (∏ j ∈ range n, f (o + j) (F (o + j) ω) x) * u x ∂π‖ ^ 2 ∂μ = ∫ ω, ‖∫ x, (∏ j ∈ range n, F (o + j) ω x) * u x ∂π‖ ^ 2 ∂μ :=
    integral_congr_ae (by filter_upwards [vf] with ω hω; rw [inner_eq_of hω])
  have := MultiplicityFree.share_le_of_decreasing hf hφ hV o n D p hp (g := g) fun d u hu hu1 => by rw [W, W]; exact dec d u hu hu1
  rwa [W] at this

/-- **Theorem 20 with Example 18.** If after each step every part that is dropped weighs, in the steps that remain, at most what each listed part weighs, the
mean squared error is at most one over the dimension `m` of the listed parts, times the scale. -/
public theorem mean_error_le_of_decreasing {hφ : ∀ a, MeasurePreserving (φ a) π π} (h : SymmetricElements μ F hφ) (hV : IsMultiplicityFree (moves hφ) V) (k : ℕ) (S : ℕ → Finset ι) {r : ℕ → ℕ}
    (e : ∀ i, OrthonormalBasis (Fin (r i)) ℂ ((S i).sup V : Submodule ℂ (Lp ℂ 2 π))) (D : ℕ) (p : Fin (D + 1) → ι) (hp : Function.Injective p)
    (dec : ∀ i < k, ∀ l ∉ S i, ∀ g ∈ V l, ∀ d, ∀ u ∈ V (p d), ‖u‖ = 1 →
      ∫ ω, ‖∫ x, (∏ j ∈ range (k - (i + 1)), F (i + 1 + j) ω x) * g x ∂π‖ ^ 2 ∂μ ≤ (∫ ω, ‖∫ x, (∏ j ∈ range (k - (i + 1)), F (i + 1 + j) ω x) * u x ∂π‖ ^ 2 ∂μ) * ‖g‖ ^ 2)
    {v : X → ℂ} (v2 : MemLp v 2 π) :
    ∫ ω, ‖∫ x, (∏ i ∈ range k, F i ω x) * v x ∂π - ∫ x, projectedState π (fun i => F i ω) (fun i j => ((e i j : Lp ℂ 2 π) : X → ℂ)) v k x ∂π‖ ^ 2 ∂μ ≤
      1 / (∑ d, (Module.finrank ℂ (V (p d)) : ℝ)) * (∏ i ∈ range k, ∫ ω, ‖F i ω‖ ^ 2 ∂μ) * ∫ x, ‖v x‖ ^ 2 ∂π := by
  have m0 : (0 : ℝ) < ∑ d, (Module.finrank ℂ (V (p d)) : ℝ) := by
    refine sum_pos (fun d _ => ?_) ⟨0, mem_univ _⟩
    have : Nontrivial (V (p d)) := Submodule.nontrivial_iff_ne_bot.2 (hV.ne_bot _)
    exact_mod_cast Module.finrank_pos (R := ℂ) (M := V (p d))
  refine mean_error_le_of_symmetricElements h hV (by positivity) k S e (fun i hi l hl g hg => ?_) v2
  have := SymmetricElements.share_le_of_decreasing h hV (i + 1) (k - (i + 1)) D p hp (dec i hi l hl g hg)
  rw [mul_assoc, one_div_mul_eq_div, le_div_iff₀ m0]
  linarith

/-- With one law for all factors, the weight of a function depends only on the number of factors. -/
private theorem SymmetricElements.weight_shift {hφ : ∀ a, MeasurePreserving (φ a) π π} (h : SymmetricElements μ F hφ) (same : ∀ i, μ.map (F i) = μ.map (F 0)) (g : Lp ℂ 2 π) (o n : ℕ) :
    ∫ ω, ‖∫ x, (∏ j ∈ range n, F (o + j) ω x) * g x ∂π‖ ^ 2 ∂μ = ∫ ω, ‖∫ x, (∏ j ∈ range n, F j ω x) * g x ∂π‖ ^ 2 ∂μ := by
  obtain ⟨f, hf, vf, one⟩ := h.exists_factors
  have fo (i) : f i = f 0 := one i 0 (same i)
  let Ψ : (ℕ → Lp ℂ 2 π) → ℝ := fun w => ‖∫ x, (∏ j ∈ range n, f 0 (w j) x) * g x ∂π‖ ^ 2
  have mΨ : Measurable Ψ := by
    have : Measurable fun q : (ℕ → Lp ℂ 2 π) × X => (∏ j ∈ range n, f 0 (q.1 j) q.2) * g q.2 :=
      (Finset.measurable_prod _ fun j _ => (hf.meas 0).comp (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd)).mul ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
    exact (StronglyMeasurable.integral_prod_right (f := fun (w : ℕ → Lp ℂ 2 π) x => (∏ j ∈ range n, f 0 (w j) x) * g x) this.stronglyMeasurable).measurable.norm.pow_const 2
  have law (o : ℕ) : μ.map (fun ω j => F (o + j) ω) = Measure.infinitePi fun _ : ℕ => μ.map (F 0) := by
    have := (iIndepFun_iff_map_fun_eq_infinitePi_map fun j => h.meas (o + j)).1 (h.indep.precomp (add_right_injective o))
    rw [this]; simp only [same]
  have key (o : ℕ) : ∫ ω, ‖∫ x, (∏ j ∈ range n, F (o + j) ω x) * g x ∂π‖ ^ 2 ∂μ = ∫ w, Ψ w ∂Measure.infinitePi fun _ : ℕ => μ.map (F 0) := by
    rw [← law o, integral_map (measurable_pi_lambda _ fun j => h.meas (o + j)).aemeasurable mΨ.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [vf] with ω hω
    simp only [Ψ]
    rw [← inner_eq_of hω]; simp only [fo]
  have k0 := key 0
  simp only [zero_add] at k0
  rw [key o, k0]

end

/-! ### Compact groups -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The projection on the line of `w`, scaled with the size of `w`. -/
private noncomputable def line (w : E) : E →L[ℂ] E := (innerSL ℂ w).smulRight w

private theorem line_apply (w x : E) : line w x = ⟪w, x⟫_ℂ • w := rfl

private theorem continuous_line : Continuous (line : E → E →L[ℂ] E) := by
  have : Continuous fun w : E => (ContinuousLinearMap.smulRightL ℂ E E) (innerSL ℂ w) w := by fun_prop
  exact this

private theorem isCompact_line (w : E) : IsCompactOperator (line w) := by
  have : IsCompactOperator (ContinuousLinearMap.toSpanSingleton ℂ w : ℂ → E) := isCompactOperator_of_locallyCompactSpace_rng _
  exact this.comp_clm (innerSL ℂ w)

/-- A compact group moves a Hilbert space by isometries, continuously at each vector. Then each closed stable subspace that is not zero contains a stable subspace with a finite dimension that is not zero. -/
private theorem exists_finite_part {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K] (ρ : Measure K) [IsProbabilityMeasure ρ] [ρ.IsMulLeftInvariant] [ρ.IsOpenPosMeasure]
    {U : K → E →ₗᵢ[ℂ] E} (mul : ∀ a b x, U (a * b) x = U a (U b x)) (cont : ∀ x, Continuous fun a => U a x) {W : Submodule ℂ E} (hW : IsClosed (W : Set E)) (stable : ∀ a, ∀ x ∈ W, U a x ∈ W) (hb : W ≠ ⊥) :
    ∃ W' ≤ W, W' ≠ ⊥ ∧ FiniteDimensional ℂ W' ∧ ∀ a, ∀ x ∈ W', U a x ∈ W' := by
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff W).1 hb
  have U1 (x : E) : U 1 x = x := (U 1).injective (by rw [← mul, one_mul])
  -- the mean of the lines that the group makes from `v`
  have cl : Continuous fun a => line (U a v) := continuous_line.comp (cont v)
  have il : Integrable (fun a => line (U a v)) ρ := cl.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set T : E →L[ℂ] E := ∫ a, line (U a v) ∂ρ with hT
  have Tx (x : E) : T x = ∫ a, ⟪U a v, x⟫_ℂ • U a v ∂ρ := by
    rw [hT, ContinuousLinearMap.integral_apply il]; simp only [line_apply]
  have ix (x : E) : Integrable (fun a => ⟪U a v, x⟫_ℂ • U a v) ρ := by
    have := il.apply_continuousLinearMap x
    simpa only [line_apply] using this
  have Tc : IsCompactOperator T := by
    have cv : Convex ℝ {A : E →L[ℂ] E | IsCompactOperator A} := by
      intro A hA B hB s t _ _ _
      exact (hA.smul s).add (hB.smul t)
    exact cv.integral_mem isClosed_setOfPred_isCompactOperator (.of_forall fun a => isCompact_line _) il
  have Ti (x y : E) : ⟪x, T y⟫_ℂ = ∫ a, ⟪U a v, y⟫_ℂ * ⟪x, U a v⟫_ℂ ∂ρ := by
    rw [Tx, ← integral_inner (ix y)]; simp only [inner_smul_right]
  have Ts : (T : E →ₗ[ℂ] E).IsSymmetric := fun x y => by
    change ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ
    rw [← inner_conj_symm, Ti, Ti, ← integral_conj]
    exact integral_congr_ae (.of_forall fun a => by simp only [map_mul, inner_conj_symm, mul_comm])
  have TU (b : K) (x : E) : T (U b x) = U b (T x) := by
    rw [Tx, Tx, ← integral_mul_left_eq_self _ b]
    refine Eq.trans ?_ ((U b).toContinuousLinearMap.integral_comp_comm (ix x))
    refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [mul, LinearIsometry.inner_map_map, LinearIsometry.coe_toContinuousLinearMap, map_smul]
  have TW (x : E) : T x ∈ W := by
    have cv : Convex ℝ (W : Set E) := fun x hx y hy s t _ _ _ => W.add_mem (W.smul_of_tower_mem s hx) (W.smul_of_tower_mem t hy)
    rw [Tx]
    exact cv.integral_mem hW (.of_forall fun a => W.smul_mem _ (stable a v hv)) (ix x)
  have T0 : T ≠ 0 := by
    intro z
    have e := Ti v v
    rw [z, zero_apply, inner_zero_right] at e
    have e' : ∫ a, ‖⟪U a v, v⟫_ℂ‖ ^ 2 ∂ρ = 0 := by
      have : ((∫ a, ‖⟪U a v, v⟫_ℂ‖ ^ 2 ∂ρ : ℝ) : ℂ) = 0 := by
        rw [← integral_complex_ofReal, e]
        refine integral_congr_ae (.of_forall fun a => ?_)
        simp only
        rw [← inner_conj_symm v, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact_mod_cast this
    have co : Continuous fun a => ‖⟪U a v, v⟫_ℂ‖ ^ 2 := by have := cont v; fun_prop
    have pos : 0 < ∫ a, ‖⟪U a v, v⟫_ℂ‖ ^ 2 ∂ρ := co.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) (x := 1) (by
      rw [U1, inner_self_eq_norm_sq_to_K]; simp [v0])
    exact pos.ne' e'
  -- an eigenspace is what we want
  obtain ⟨c, hc, c0⟩ : ∃ c, Module.End.HasEigenvalue (T : E →ₗ[ℂ] E) c ∧ c ≠ 0 := by
    by_contra hn
    push Not at hn
    exact T0 ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero Tc Ts).1 hn)
  have fin : FiniteDimensional ℂ (Module.End.eigenspace (T : E →ₗ[ℂ] E) c) := ContinuousLinearMap.finite_dimensional_eigenspace Tc c c0
  have me {x : E} : x ∈ Module.End.eigenspace (T : E →ₗ[ℂ] E) c ↔ T x = c • x := Module.End.mem_eigenspace_iff
  have sub : Module.End.eigenspace (T : E →ₗ[ℂ] E) c ≤ W := fun x hx => by
    have : x = c⁻¹ • T x := by rw [me.1 hx, smul_smul, inv_mul_cancel₀ c0, one_smul]
    rw [this]; exact W.smul_mem _ (TW x)
  exact ⟨_, sub, hc, fin, fun a x hx => me.2 (by rw [TU, me.1 hx, map_smul])⟩

/-- **Irreducible parts are finite-dimensional.** A compact group moves a Hilbert space by isometries, continuously at each vector. Then each closed subspace that is stable and irreducible has a finite dimension. -/
public theorem finiteDimensional_of_irreducible {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K] (ρ : Measure K) [IsProbabilityMeasure ρ] [ρ.IsMulLeftInvariant] [ρ.IsOpenPosMeasure]
    {U : K → E →ₗᵢ[ℂ] E} (mul : ∀ a b x, U (a * b) x = U a (U b x)) (cont : ∀ x, Continuous fun a => U a x) {W : Submodule ℂ E} (hW : IsClosed (W : Set E)) (stable : ∀ a, ∀ x ∈ W, U a x ∈ W)
    (irreducible : ∀ W' ≤ W, IsClosed (W' : Set E) → (∀ a, ∀ x ∈ W', U a x ∈ W') → W' = ⊥ ∨ W' = W) : FiniteDimensional ℂ W := by
  by_cases hb : W = ⊥
  · subst hb; infer_instance
  obtain ⟨W', le, ne, fin, st⟩ := exists_finite_part ρ mul cont hW stable hb
  rcases irreducible W' le (Submodule.closed_of_finiteDimensional _) st with h | h
  · exact absurd h ne
  · rwa [h] at fin

/-- If the group is commutative, some vector in the subspace is only multiplied by numbers. -/
private theorem exists_common_eigenvector {K : Type*} [CommGroup K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K] (ρ : Measure K) [IsProbabilityMeasure ρ] [ρ.IsMulLeftInvariant] [ρ.IsOpenPosMeasure]
    {U : K → E →ₗᵢ[ℂ] E} (mul : ∀ a b x, U (a * b) x = U a (U b x)) (cont : ∀ x, Continuous fun a => U a x) {W : Submodule ℂ E} (hW : IsClosed (W : Set E)) (stable : ∀ a, ∀ x ∈ W, U a x ∈ W) (hb : W ≠ ⊥) :
    ∃ u ∈ W, u ≠ 0 ∧ ∃ c : K → ℂ, ∀ a, U a u = c a • u := by
  obtain ⟨W', le, ne, fin, st⟩ := exists_finite_part ρ mul cont hW stable hb
  -- the smallest dimension
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℂ W' = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing W' with
  | _ n ih =>
    have nt : Nontrivial W' := Submodule.nontrivial_iff_ne_bot.2 ne
    by_cases all : ∀ a, ∃ c : ℂ, ∀ x ∈ W', U a x = c • x
    · choose c hc using all
      obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff W').1 ne
      exact ⟨u, le hu, u0, c, fun a => hc a u hu⟩
    push Not at all
    obtain ⟨a, ha⟩ := all
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((U a : E →ₗ[ℂ] E).restrict (st a))
    obtain ⟨⟨v, vW⟩, hv⟩ := hc.exists_hasEigenvector
    have ev : U a v = c • v := congrArg Subtype.val hv.apply_eq_smul
    have v0 : v ≠ 0 := fun h => hv.2 (Subtype.ext h)
    let M : Submodule ℂ E := W' ⊓ Module.End.eigenspace (U a : E →ₗ[ℂ] E) c
    have mM {x : E} : x ∈ M ↔ x ∈ W' ∧ U a x = c • x := Submodule.mem_inf.trans (and_congr Iff.rfl Module.End.mem_eigenspace_iff)
    have lt : M < W' := by
      refine lt_of_le_of_ne inf_le_left fun h => ?_
      obtain ⟨x, hx, hn⟩ := ha c
      exact hn (mM.1 (h ▸ hx)).2
    have fM : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le lt.le
    refine ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt lt) M (lt.le.trans le) ((Submodule.ne_bot_iff _).2 ⟨v, mM.2 ⟨vW, ev⟩, v0⟩) fM (fun b x hx => ?_) rfl
    obtain ⟨h1, h2⟩ := mM.1 hx
    exact mM.2 ⟨st b x h1, by rw [← mul, mul_comm, mul, h2, map_smul]⟩

end

/-! ### Gelfand pairs -/

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {ρ : Measure G} {H : Subgroup G} [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]

/-- The group moves `G ⧸ H`. As in the note, `x` sends the function `f` to `y ↦ f (x⁻¹ y)`. -/
@[expose] public def turn (H : Subgroup G) (x : G) (y : G ⧸ H) : G ⧸ H := x⁻¹ • y

/-- The invariant measure on `G ⧸ H`: the image of the Haar measure. -/
@[expose] public noncomputable def quotientMeasure (ρ : Measure G) (H : Subgroup G) [MeasurableSpace (G ⧸ H)] : Measure (G ⧸ H) := ρ.map (QuotientGroup.mk : G → G ⧸ H)

public theorem measurePreserving_turn [ρ.IsMulLeftInvariant] (x : G) : MeasurePreserving (turn H x) (quotientMeasure ρ H) (quotientMeasure ρ H) := by
  have mk : Measurable (QuotientGroup.mk : G → G ⧸ H) := continuous_quotient_mk'.measurable
  have mt : Measurable (turn H x) := (continuous_const_smul x⁻¹).measurable
  refine ⟨mt, ?_⟩
  rw [quotientMeasure, Measure.map_map mt mk]
  have : turn H x ∘ (QuotientGroup.mk : G → G ⧸ H) = QuotientGroup.mk ∘ fun y => x⁻¹ * y := by funext y; rfl
  rw [this, ← Measure.map_map mk (measurable_const_mul _), map_mul_left_eq_self]

public instance [IsProbabilityMeasure ρ] : IsProbabilityMeasure (quotientMeasure ρ H) := Measure.isProbabilityMeasure_map (continuous_quotient_mk'.measurable (f := (QuotientGroup.mk : G → G ⧸ H))).aemeasurable

/-- **A Gelfand pair with its irreducible parts.** The square integrable functions on `G ⧸ H` are the direct sum of the closed subspaces `V d`, which are irreducible under `G`, and no two of them are isomorphic. -/
@[expose] public def IsGelfandDecomposition (ρ : Measure G) [ρ.IsMulLeftInvariant] (H : Subgroup G) [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] {ι : Type*} (V : ι → Submodule ℂ (Lp ℂ 2 (quotientMeasure ρ H))) : Prop :=
  IsMultiplicityFree (moves (measurePreserving_turn (ρ := ρ) (H := H))) V

variable [ρ.IsHaarMeasure] [IsProbabilityMeasure ρ] [ρ.InnerRegular] {ι : Type*} {V : ι → Submodule ℂ (Lp ℂ 2 (quotientMeasure ρ H))}

private theorem t2_quotient (hH : IsClosed (H : Set G)) : T2Space (G ⧸ H) := by
  rw [t2Space_iff_of_isOpenQuotientMap (QuotientGroup.isOpenQuotientMap_mk (N := H))]
  have : {q : G × G | (QuotientGroup.mk q.1 : G ⧸ H) = QuotientGroup.mk q.2} = (fun q : G × G => q.1⁻¹ * q.2) ⁻¹' (H : Set G) := by
    ext q; exact QuotientGroup.eq
  rw [this]; exact hH.preimage (by fun_prop)

private theorem turn_mul (a b : G) (g : Lp ℂ 2 (quotientMeasure ρ H)) : moves (measurePreserving_turn (ρ := ρ) (H := H)) (a * b) g = moves measurePreserving_turn a (moves measurePreserving_turn b g) := by
  have : turn H (a * b) = turn H b ∘ turn H a := by funext y; simp only [turn, Function.comp, mul_inv_rev, mul_smul]
  apply Lp.ext
  have e1 := Lp.coeFn_compMeasurePreserving g (measurePreserving_turn (ρ := ρ) (H := H) (a * b))
  have e2 := Lp.coeFn_compMeasurePreserving g (measurePreserving_turn (ρ := ρ) (H := H) b)
  have e3 := Lp.coeFn_compMeasurePreserving (moves (measurePreserving_turn (ρ := ρ) (H := H)) b g) (measurePreserving_turn (ρ := ρ) (H := H) a)
  refine e1.trans (Filter.EventuallyEq.symm (e3.trans ?_))
  refine ((measurePreserving_turn (ρ := ρ) (H := H) a).quasiMeasurePreserving.ae_eq_comp e2).trans (.of_eq ?_)
  rw [this]; rfl

private theorem continuous_turn (hH : IsClosed (H : Set G)) (g : Lp ℂ 2 (quotientMeasure ρ H)) : Continuous fun a => moves (measurePreserving_turn (ρ := ρ) (H := H)) a g := by
  have t2 := t2_quotient hH
  have reg : (quotientMeasure ρ H).InnerRegular := Measure.InnerRegular.map_of_continuous continuous_quotient_mk'
  have smi : SMulInvariantMeasure G (G ⧸ H) (quotientMeasure ρ H) := ⟨fun x s hs => by
    have := (measurePreserving_turn (ρ := ρ) (H := H) x⁻¹).measure_preimage hs.nullMeasurableSet
    have e : turn H x⁻¹ = fun y => x • y := by funext y; simp only [turn, inv_inv]
    rw [e] at this; exact this⟩
  have : Continuous fun a : G => DomMulAct.mk a⁻¹ • g := by
    have h2 : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
    exact (DomMulAct.mkHomeomorph.continuous.comp continuous_inv).smul continuous_const
  exact this

/-- The irreducible parts of a compact Gelfand pair are finite-dimensional. -/
public theorem finiteDimensional_part (hH : IsClosed (H : Set G)) (hV : IsGelfandDecomposition ρ H V) (d : ι) : FiniteDimensional ℂ (V d) :=
  finiteDimensional_of_irreducible ρ (U := moves (measurePreserving_turn (ρ := ρ) (H := H))) turn_mul (continuous_turn hH) (hV.closed d) (hV.stable d) (hV.irreducible d)

/-- **The definition as printed is enough** (Definition 1 and Lemma 3 of the note). Closed irreducible parts, no two of them isomorphic, whose sum is dense, are orthogonal to each other, because they have a finite dimension. So they are a decomposition in the sense of this module. -/
public theorem isGelfandDecomposition_of_irreducible (hH : IsClosed (H : Set G)) (closed : ∀ d, IsClosed (V d : Set (Lp ℂ 2 (quotientMeasure ρ H)))) (ne_bot : ∀ d, V d ≠ ⊥)
    (stable : ∀ d a, ∀ u ∈ V d, moves (measurePreserving_turn (ρ := ρ) (H := H)) a u ∈ V d)
    (irreducible : ∀ d, ∀ W ≤ V d, IsClosed (W : Set (Lp ℂ 2 (quotientMeasure ρ H))) → (∀ a, ∀ u ∈ W, moves (measurePreserving_turn (ρ := ρ) (H := H)) a u ∈ W) → W = ⊥ ∨ W = V d)
    (dense : (⨆ d, V d).topologicalClosure = ⊤)
    (noniso : ∀ d d', (∃ T : V d ≃L[ℂ] V d', ∀ a (u w : V d), moves (measurePreserving_turn (ρ := ρ) (H := H)) a u = w → moves (measurePreserving_turn (ρ := ρ) (H := H)) a (T u) = T w) → d = d') :
    IsGelfandDecomposition ρ H V :=
  have : ∀ d, FiniteDimensional ℂ (V d) := fun d => finiteDimensional_of_irreducible ρ (U := moves (measurePreserving_turn (ρ := ρ) (H := H))) turn_mul (continuous_turn hH) (closed d) (stable d) (irreducible d)
  IsMultiplicityFree.of_irreducible ne_bot stable irreducible dense noniso

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace (Lp ℂ 2 (quotientMeasure ρ H))] [BorelSpace (Lp ℂ 2 (quotientMeasure ρ H))] {F : ℕ → Ω → Lp ℂ 2 (quotientMeasure ρ H)}

private theorem size_eq (h : SymmetricElements μ F (measurePreserving_turn (ρ := ρ) (H := H))) (same : ∀ i, μ.map (F i) = μ.map (F 0)) (i : ℕ) : ∫ ω, ‖F i ω‖ ^ 2 ∂μ = ∫ ω, ‖F 0 ω‖ ^ 2 ∂μ := by
  have m : Continuous fun u : Lp ℂ 2 (quotientMeasure ρ H) => ‖u‖ ^ 2 := by fun_prop
  have q (i) : ∫ ω, ‖F i ω‖ ^ 2 ∂μ = ∫ u, ‖u‖ ^ 2 ∂μ.map (F i) := (integral_map (h.meas i).aemeasurable m.measurable.aestronglyMeasurable).symm
  rw [q i, q 0, same i]

/-- **Products of random functions on a compact Gelfand pair.** Let `F 0, F 1, …` be independent random elements of L² with one law, which is invariant under `G` and has a finite mean `t` of the squared size. Fix any finite set `S` of irreducible parts, for example the first `D + 1` in some order. Let `c` be a share such that
for each number `j` of factors each other part weighs at most `c * t ^ j`. Then the estimate that projects on the parts in `S` after each of the `k` factors has a mean squared error of at most `c * t ^ k`. -/
public theorem gelfand_pair_error (hH : IsClosed (H : Set G)) (hV : IsGelfandDecomposition ρ H V) (h : SymmetricElements μ F (measurePreserving_turn (ρ := ρ) (H := H))) (same : ∀ i, μ.map (F i) = μ.map (F 0)) (S : Finset ι) {r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ (S.sup V : Submodule ℂ (Lp ℂ 2 (quotientMeasure ρ H)))) {c : ℝ} (c0 : 0 ≤ c)
    (small : ∀ j, ∀ d ∉ S, ∀ g ∈ V d, ∫ ω, ‖∫ x, (∏ i ∈ range j, F i ω x) * g x ∂quotientMeasure ρ H‖ ^ 2 ∂μ ≤ c * (∫ ω, ‖F 0 ω‖ ^ 2 ∂μ) ^ j * ‖g‖ ^ 2) (k : ℕ) :
    ∫ ω, ‖∫ x, ∏ i ∈ range k, F i ω x ∂quotientMeasure ρ H - ∫ x, projectedState (quotientMeasure ρ H) (fun i => F i ω) (fun _ j => ((e j : Lp ℂ 2 (quotientMeasure ρ H)) : G ⧸ H → ℂ)) (fun _ => 1) k x ∂quotientMeasure ρ H‖ ^ 2 ∂μ ≤ c * (∫ ω, ‖F 0 ω‖ ^ 2 ∂μ) ^ k := by
  have fin := finiteDimensional_part hH hV
  have sz (i) : ∫ ω, ‖F i ω‖ ^ 2 ∂μ = ∫ ω, ‖F 0 ω‖ ^ 2 ∂μ := size_eq h same i
  have := mean_error_le_of_symmetricElements h hV c0 k (fun _ => S) (fun _ => e) (fun i _ d hd g hg => by
    rw [h.weight_shift same g (i + 1)]; simp only [sz, prod_const, card_range]; exact small _ d hd g hg) (memLp_const (1 : ℂ))
  simpa only [sz, prod_const, card_range, mul_one, norm_one, one_pow, integral_const, probReal_univ, smul_eq_mul] using this

/-- **Keep all small parts.** If each irreducible part that is dropped has at least `d` dimensions, the mean squared error is at most `t ^ k / d`. No spectrum needs to be computed. -/
public theorem gelfand_pair_error_of_large_parts (hH : IsClosed (H : Set G)) (hV : IsGelfandDecomposition ρ H V) (h : SymmetricElements μ F (measurePreserving_turn (ρ := ρ) (H := H))) (same : ∀ i, μ.map (F i) = μ.map (F 0)) (S : Finset ι) {r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ (S.sup V : Submodule ℂ (Lp ℂ 2 (quotientMeasure ρ H)))) {d : ℕ} (d0 : 0 < d) (large : ∀ l ∉ S, d ≤ Module.finrank ℂ (V l)) (k : ℕ) :
    ∫ ω, ‖∫ x, ∏ i ∈ range k, F i ω x ∂quotientMeasure ρ H - ∫ x, projectedState (quotientMeasure ρ H) (fun i => F i ω) (fun _ j => ((e j : Lp ℂ 2 (quotientMeasure ρ H)) : G ⧸ H → ℂ)) (fun _ => 1) k x ∂quotientMeasure ρ H‖ ^ 2 ∂μ ≤ (∫ ω, ‖F 0 ω‖ ^ 2 ∂μ) ^ k / d := by
  have fin := finiteDimensional_part hH hV
  have d0' : (0 : ℝ) < d := by exact_mod_cast d0
  have t0 : 0 ≤ ∫ ω, ‖F 0 ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have sz (i) : ∫ ω, ‖F i ω‖ ^ 2 ∂μ = ∫ ω, ‖F 0 ω‖ ^ 2 ∂μ := size_eq h same i
  refine (gelfand_pair_error hH hV h same S e (c := 1 / d) (by positivity) (fun j l hl g hg => ?_) k).trans (le_of_eq (by ring))
  refine (h.share_le hV j hg).trans ?_
  simp only [sz, prod_const, card_range]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le d0' (by exact_mod_cast large l hl)) (pow_nonneg t0 _)) (sq_nonneg _)

end

/-! ### Commutative groups -/

section
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {ρ : Measure G} {H : Subgroup G} [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] [ρ.IsHaarMeasure] [IsProbabilityMeasure ρ] [ρ.InnerRegular]

private theorem continuous_val : Continuous fun z : Circle => (z : ℂ) := by fun_prop

private theorem memLp_character (χ : (G ⧸ H) →ₜ* Circle) : MemLp (fun y => (χ y : ℂ)) 2 (quotientMeasure ρ H) :=
  .of_bound (continuous_val.comp χ.continuous_toFun).measurable.aestronglyMeasurable 1 (.of_forall fun _ => (Circle.norm_coe _).le)

/-- A continuous character of `G ⧸ H`, as an element of L². -/
public noncomputable def character (ρ : Measure G) [ρ.IsHaarMeasure] [IsProbabilityMeasure ρ] [ρ.InnerRegular] (H : Subgroup G) [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] (χ : (G ⧸ H) →ₜ* Circle) : Lp ℂ 2 (quotientMeasure ρ H) := (memLp_character χ).toLp

public theorem character_ae (χ : (G ⧸ H) →ₜ* Circle) : character ρ H χ =ᵐ[quotientMeasure ρ H] fun y => (χ y : ℂ) := (memLp_character χ).coeFn_toLp

private theorem moves_character (a : G) (χ : (G ⧸ H) →ₜ* Circle) : moves (measurePreserving_turn (ρ := ρ) (H := H)) a (character ρ H χ) = (χ (QuotientGroup.mk a⁻¹) : ℂ) • character ρ H χ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (character ρ H χ) (measurePreserving_turn (ρ := ρ) (H := H) a), (measurePreserving_turn (ρ := ρ) (H := H) a).quasiMeasurePreserving.ae_eq_comp (character_ae χ), Lp.coeFn_smul (χ (QuotientGroup.mk a⁻¹) : ℂ) (character ρ H χ), character_ae (ρ := ρ) χ] with y h1 h2 h3 h4
  refine h1.trans (h2.trans ?_)
  rw [h3, Pi.smul_apply, h4, smul_eq_mul]
  have : turn H a y = QuotientGroup.mk a⁻¹ * y := by obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y; rfl
  simp only [Function.comp, this, map_mul, Circle.coe_mul]

private theorem character_ne (χ : (G ⧸ H) →ₜ* Circle) : character ρ H χ ≠ 0 := fun h => by
  have z := character_ae (ρ := ρ) χ
  rw [h] at z
  obtain ⟨y, h1, h2⟩ := (z.and (Lp.coeFn_zero ℂ 2 (quotientMeasure ρ H))).exists
  rw [h2] at h1
  exact Circle.coe_ne_zero _ h1.symm

private theorem character_ext {χ ψ : (G ⧸ H) →ₜ* Circle} (h : ∀ a : G, (χ (QuotientGroup.mk a⁻¹) : ℂ) = ψ (QuotientGroup.mk a⁻¹)) : χ = ψ := by
  refine ContinuousMonoidHom.ext fun y => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  have := h g⁻¹
  rw [inv_inv] at this
  exact Circle.coe_injective this

/-- What is orthogonal to all characters and is only multiplied by numbers is zero. -/
private theorem eq_zero_of_eigen (hH : IsClosed (H : Set G)) {u : Lp ℂ 2 (quotientMeasure ρ H)} {c : G → ℂ} (hc : ∀ a, moves (measurePreserving_turn (ρ := ρ) (H := H)) a u = c a • u) (o : ∀ χ, ⟪character ρ H χ, u⟫_ℂ = 0) : u = 0 := by
  by_contra u0
  set U := moves (measurePreserving_turn (ρ := ρ) (H := H)) with hU
  have inj {x y : ℂ} (h : x • u = y • u) : x = y := smul_left_injective ℂ u0 h
  have cm (a b) : c (a * b) = c a * c b := inj (by rw [← hc, turn_mul, hc, map_smul, hc, smul_smul, mul_comm])
  have n0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 u0
  have c1 (a) : ‖c a‖ = 1 := by
    have := (U a).norm_map u
    rw [hc, norm_smul] at this
    exact mul_right_cancel₀ n0 (this.trans (one_mul _).symm)
  have cc : Continuous c := by
    have : c = fun a => ⟪u, U a u⟫_ℂ / ⟪u, u⟫_ℂ := by
      funext a; rw [hc, inner_smul_right, mul_div_cancel_right₀ _ (inner_self_ne_zero.2 u0)]
    rw [this]; exact (continuous_const.inner (continuous_turn hH u)).div_const _
  have ch (h : G) (hh : h ∈ H) : c h = 1 := inj (by
    rw [← hc, one_smul]
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving u (measurePreserving_turn (ρ := ρ) (H := H) h)).trans (.of_eq ?_)
    funext y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    have : turn H h (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk g := QuotientGroup.eq.2 (by simpa [mul_comm] using hh)
    simp only [Function.comp, this])
  -- the numbers form a character
  let χ₀ : G →* Circle :=
    { toFun := fun a => ⟨conj (c a), mem_sphere_zero_iff_norm.2 (by rw [RCLike.norm_conj, c1])⟩
      map_one' := Circle.ext (by simp [ch 1 H.one_mem])
      map_mul' := fun a b => Circle.ext (by change conj (c (a * b)) = conj (c a) * conj (c b); rw [cm, map_mul]) }
  have χ₀c : Continuous χ₀ := (RCLike.continuous_conj.comp cc).subtype_mk _
  let χ : (G ⧸ H) →ₜ* Circle := ⟨QuotientGroup.lift H χ₀ fun h hh => Circle.ext (by change conj (c h) = 1; rw [ch h hh, map_one]), χ₀c.quotient_lift _⟩
  have χm (g : G) : (χ (QuotientGroup.mk g) : ℂ) = conj (c g) := rfl
  -- no continuous function sees `u`
  have t2 := t2_quotient hH
  have reg : (quotientMeasure ρ H).InnerRegular := Measure.InnerRegular.map_of_continuous continuous_quotient_mk'
  have key (f : C(G ⧸ H, ℂ)) : ⟪ContinuousMap.toLp 2 (quotientMeasure ρ H) ℂ f, u⟫_ℂ = 0 := by
    set F := ContinuousMap.toLp (E := ℂ) 2 (quotientMeasure ρ H) ℂ f with hF
    let D : G → C(G ⧸ H, ℂ) := fun a => conj (c a) • f.comp ⟨turn H a, continuous_const_smul a⁻¹⟩
    have Dc : Continuous D := by
      refine (RCLike.continuous_conj.comp cc).smul (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
      change Continuous fun q : G × (G ⧸ H) => f (q.1⁻¹ • q.2)
      exact f.continuous.comp (continuous_fst.inv.smul continuous_snd)
    have Di : Integrable D ρ := Dc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have DL (a) : ContinuousMap.toLp (E := ℂ) 2 (quotientMeasure ρ H) ℂ (D a) = conj (c a) • U a F := by
      rw [map_smul]; congr 1
    have each (a) : ⟪ContinuousMap.toLp (E := ℂ) 2 (quotientMeasure ρ H) ℂ (D a), u⟫_ℂ = ⟪F, u⟫_ℂ := by
      rw [DL, inner_smul_left, RCLike.conj_conj, ← inner_smul_right, ← hc, (U a).inner_map_map]
    -- the mean is a multiple of the character
    have inv : ρ.IsInvInvariant := inferInstance
    have mean : ∫ a, D a ∂ρ = (∫ b, c b * f (QuotientGroup.mk b) ∂ρ) • (⟨fun y => (χ y : ℂ), continuous_val.comp χ.continuous_toFun⟩ : C(G ⧸ H, ℂ)) := by
      ext y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      rw [ContinuousMap.integral_apply Di]
      change ∫ a, conj (c a) * f (turn H a (QuotientGroup.mk g)) ∂ρ = (∫ b, c b * f (QuotientGroup.mk b) ∂ρ) * conj (c g)
      rw [← integral_div_left_eq_self _ ρ g, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun b => ?_)
      have e1 : turn H (g / b) (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk b := congrArg QuotientGroup.mk (by simp [div_eq_mul_inv, mul_comm])
      have e2 : conj (c (g / b)) = c b * conj (c g) := by
        have h1 : c g = c (g / b) * c b := by rw [← cm, div_mul_cancel]
        have h2 : c b * conj (c b) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, c1]; simp
        rw [h1, map_mul]; linear_combination -(conj (c (g / b))) * h2
      simp only [e1, e2]; ring
    have := congrArg (fun z => ⟪ContinuousMap.toLp (E := ℂ) 2 (quotientMeasure ρ H) ℂ z, u⟫_ℂ) mean
    rw [← ContinuousLinearMap.integral_comp_comm _ Di, map_smul, inner_smul_left] at this
    have o' : ⟪ContinuousMap.toLp (E := ℂ) 2 (quotientMeasure ρ H) ℂ (⟨fun y => (χ y : ℂ), continuous_val.comp χ.continuous_toFun⟩ : C(G ⧸ H, ℂ)), u⟫_ℂ = 0 := by
      rw [← o χ]; congr 1
    rw [o', mul_zero, ← inner_conj_symm, ← integral_inner ((ContinuousMap.toLp (E := ℂ) 2 (quotientMeasure ρ H) ℂ).integrable_comp Di), ← integral_conj] at this
    simp only [inner_conj_symm, each, integral_const, probReal_univ, one_smul] at this
    exact this
  have dn := ContinuousMap.toLp_denseRange ℂ (E := ℂ) (p := 2) (μ := quotientMeasure ρ H) (by norm_num)
  exact u0 (dn.eq_zero_of_inner_right ℂ key)

/-- **Every compact commutative group with a closed subgroup is a Gelfand pair, and the parts are its characters.** Each continuous character of `G ⧸ H` spans one irreducible part. This is the general form of Example 5 of the note, which takes the trivial subgroup. No countability is assumed. -/
public theorem isGelfandDecomposition_characters (hH : IsClosed (H : Set G)) : IsGelfandDecomposition ρ H fun χ : (G ⧸ H) →ₜ* Circle => ℂ ∙ character ρ H χ := by
  have act (a : G) (χ : (G ⧸ H) →ₜ* Circle) {u : Lp ℂ 2 (quotientMeasure ρ H)} (hu : u ∈ ℂ ∙ character ρ H χ) : moves (measurePreserving_turn (ρ := ρ) (H := H)) a u = (χ (QuotientGroup.mk a⁻¹) : ℂ) • u := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [map_smul, moves_character, smul_comm]
  have st (a : G) (χ : (G ⧸ H) →ₜ* Circle) (u : Lp ℂ 2 (quotientMeasure ρ H)) (hu : u ∈ ℂ ∙ character ρ H χ) : moves (measurePreserving_turn (ρ := ρ) (H := H)) a u ∈ ℂ ∙ character ρ H χ := by
    rw [act a χ hu]; exact Submodule.smul_mem _ _ hu
  refine ⟨fun χ => Submodule.closed_of_finiteDimensional _, fun χ => ?_, fun χ a u hu => st a χ u hu, fun χ W hW _ _ => ?_, fun χ ψ hne => ?_, ?_, fun χ ψ hT => ?_⟩
  · rw [ne_eq, Submodule.span_singleton_eq_bot]; exact character_ne χ
  · exact (nonzero_span_atom _ (character_ne χ)).le_iff.1 hW
  · rw [Submodule.isOrtho_span]
    rintro _ rfl _ rfl
    by_contra h
    refine hne (character_ext fun a => ?_)
    have := (moves (measurePreserving_turn (ρ := ρ) (H := H)) a).inner_map_map (character ρ H χ) (character ρ H ψ)
    rw [moves_character, moves_character, inner_smul_left, inner_smul_right, ← mul_assoc] at this
    have e := mul_right_cancel₀ h (this.trans (one_mul _).symm)
    have e2 : (χ (QuotientGroup.mk a⁻¹) : ℂ) * conj (χ (QuotientGroup.mk a⁻¹) : ℂ) = 1 := by rw [Complex.mul_conj, Circle.normSq_coe]; simp
    linear_combination -(χ (QuotientGroup.mk a⁻¹) : ℂ) * e + (ψ (QuotientGroup.mk a⁻¹) : ℂ) * e2
  · set W := (⨆ χ : (G ⧸ H) →ₜ* Circle, ℂ ∙ character ρ H χ) with hW
    rw [Submodule.topologicalClosure_eq_top_iff]
    by_contra hb
    have U1 (x : Lp ℂ 2 (quotientMeasure ρ H)) : moves (measurePreserving_turn (ρ := ρ) (H := H)) 1 x = x := (moves (measurePreserving_turn (ρ := ρ) (H := H)) 1).injective (by rw [← turn_mul, one_mul])
    have sW (a : G) (x) (hx : x ∈ W) : moves (measurePreserving_turn (ρ := ρ) (H := H)) a x ∈ W := by
      have : W ≤ W.comap (moves (measurePreserving_turn (ρ := ρ) (H := H)) a).toLinearMap := iSup_le fun χ u hu => Submodule.mem_iSup_of_mem χ (st a χ u hu)
      exact this hx
    obtain ⟨u, hu, u0, c, hc⟩ := exists_common_eigenvector ρ turn_mul (continuous_turn hH) W.isClosed_orthogonal (fun a x hx => (Submodule.mem_orthogonal _ _).2 fun w hw => by
      rw [← (moves (measurePreserving_turn (ρ := ρ) (H := H)) a⁻¹).inner_map_map, ← turn_mul, inv_mul_cancel, U1]
      exact (Submodule.mem_orthogonal _ _).1 hx _ (sW _ _ hw)) hb
    exact u0 (eq_zero_of_eigen hH hc fun χ => (Submodule.mem_orthogonal _ _).1 hu _ (Submodule.mem_iSup_of_mem χ (Submodule.mem_span_singleton_self _)))
  · obtain ⟨T, hT⟩ := hT
    let u : ↥(ℂ ∙ character ρ H χ) := ⟨_, Submodule.mem_span_singleton_self _⟩
    have Tu : (T u : Lp ℂ 2 (quotientMeasure ρ H)) ≠ 0 := fun h => by
      have : u = 0 := T.injective (by rw [map_zero]; exact Subtype.ext h)
      exact character_ne χ (congrArg Subtype.val this)
    refine character_ext fun a => ?_
    have h := hT a u ((χ (QuotientGroup.mk a⁻¹) : ℂ) • u) (act a χ u.2)
    rw [act a ψ (T u).2, map_smul] at h
    exact (smul_left_injective ℂ Tu h).symm

end

end AISafetyAtlas.Learning.GelfandPairs

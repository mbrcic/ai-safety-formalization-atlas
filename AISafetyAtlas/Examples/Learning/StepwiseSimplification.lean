module

public import AISafetyAtlas.Learning.StepwiseSimplification
public import AISafetyAtlas.Learning.ErrorOverAllBudgets
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic

/-!
# Examples: simplify a long computation step by step

A formula is a list of `k` clauses over `n` bits. Clause `i` looks at the bits in `S i` and fails for exactly one pattern of them. Which bits a clause
looks at is fixed, in any way; which pattern fails is drawn at random. What share of all `2 ^ n` inputs meets all clauses?

* `random_shift` -- the hypotheses of the general theorem hold for any functions that are shifted at random.
* `random_shift_budgets` -- the errors over all budgets of Basu et al. for any functions of bits shifted at random, not only clauses.
* `random_signs` -- the share is found with a mean squared error of at most `∏ (1 - 2 ^ (-|S i|)) / (m + 1)` with states of `m` directions.
* `any_patterns` -- if some patterns are more likely than others, orthogonal projections give a bound with the number of clauses `k` as a factor.
* `any_patterns_of_moment` -- with projections that fit the state the factor `k` goes away.
* `any_patterns_le_sampling` -- the same with the mean share itself as the scale.
* `any_patterns_of_inputs` -- patterns that depend on each other, by reading fixed inputs.
* `split_correlated` -- one simplification in two dimensions.
* `halfspaces` -- random halfspaces with any laws, by fixed points.
* `random_permanent` -- the permanent of a matrix with independent columns.
-/

namespace AISafetyAtlas.Examples.Learning.StepwiseSimplification

open AISafetyAtlas.Learning.StepwiseSimplification MeasureTheory ProbabilityTheory Finset

variable {G : Type*} [Fintype G] [AddCommGroup G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- Each draw is uniform, and the draws are independent. -/
public noncomputable def draws (G : Type*) [Fintype G] [MeasurableSpace G] : Measure (ℕ → G) := Measure.infinitePi fun _ => uniformOn (Set.univ : Set G)

private instance : IsProbabilityMeasure (uniformOn (Set.univ : Set G)) := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

private instance : IsProbabilityMeasure (draws G) := by unfold draws; infer_instance

private theorem integral_draw (i : ℕ) (g : G → ℝ) : ∫ ω, g (ω i) ∂draws G = mean g := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => uniformOn (Set.univ : Set G)) i)
  have m : Measurable g := measurable_of_finite g
  rw [draws, ← integral_map (φ := fun ω : ℕ → G => ω i) h.measurable.aemeasurable (f := g) m.aestronglyMeasurable, show Measure.map (fun ω : ℕ → G => ω i) _ = _ from h.map_eq,
    integral_fintype (Integrable.of_finite), mean, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
  simp; ring

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
private theorem mean_shift (g : G → ℝ) (c : G) : mean (fun w => g (c - w)) = mean g := by
  rw [mean, mean]; congr 1; exact Equiv.sum_comp (Equiv.subLeft c) g

/-- **Functions that are shifted at random meet the hypotheses.** Here `f i` is any function, and `ω i` is drawn uniformly. -/
public theorem random_shift [DecidableEq G] (f : ℕ → G → ℝ) (k m : ℕ) :
    ∃ P : ℕ → Matrix G G ℝ, (∀ i, (P i).transpose = P i ∧ P i * P i = P i ∧ (P i).rank ≤ m) ∧
      ∫ ω, (mean (∏ i ∈ range k, fun x => f i (x - ω i)) - mean (productEstimate (fun i x => f i (x - ω i)) P k)) ^ 2 ∂draws G ≤
        (∏ i ∈ range k, mean fun x => f i x ^ 2) / (m + 1) := by
  have h : RandomFactors (draws G) (fun i ω x => f i (x - ω i)) fun i => mean fun x => f i x ^ 2 := by
    refine ⟨fun i => ?_, fun i x => ?_, ?_, fun i => ?_, fun i x => ?_⟩
    · exact (measurable_of_finite fun w : G => fun x => f i (x - w)).comp (measurable_pi_apply i)
    · exact (MemLp.of_discrete (f := fun w : G => f i (x - w)) (μ := uniformOn Set.univ)).comp_measurePreserving
        (measurePreserving_eval_infinitePi (fun _ : ℕ => uniformOn (Set.univ : Set G)) i)
    · exact iIndepFun_infinitePi (X := fun i (w : G) x => f i (x - w)) fun i => measurable_of_finite _
    · exact div_nonneg (sum_nonneg fun x _ => sq_nonneg _) (Nat.cast_nonneg _)
    · exact ((integral_draw i fun w => f i (x - w) ^ 2).trans (mean_shift (fun w => f i w ^ 2) x)).le
  obtain ⟨P, hP, e⟩ := exists_product_estimate_of_shift h (fun i g x y => by
    rw [integral_draw i fun w => f i (x + g - w) * f i (y + g - w), integral_draw i fun w => f i (x - w) * f i (y - w), mean, mean,
      ← Equiv.sum_comp (Equiv.addRight g)]
    simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub]) k m
  exact ⟨P, fun i => ⟨(hP i).1, (hP i).2.1, (hP i).2.2.1⟩, e⟩

/-- **Errors over all budgets beyond clauses** (Theorem 5.1 of Basu et al., for any independent factors whose second moments do not
change under shifts). Any functions `f i` of `n` bits, each shifted by its own uniform random input: for each budget `m` there are
projections of rank at most `m` whose squared errors are `0` from `m = 2 ^ n` on and add up over `m = 1, 2, …` to at most
`∏ mean (f i ^ 2)`. -/
public theorem random_shift_budgets {n : ℕ} (f : ℕ → (Fin n → ZMod 2) → ℝ) (L : ℕ) :
    ∃ P : ℕ → ℕ → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ, (∀ m i, (P m i).transpose = P m i ∧ P m i * P m i = P m i ∧ (P m i).rank ≤ m) ∧
      (∀ m, 2 ^ n ≤ m → AISafetyAtlas.Learning.ErrorOverAllBudgets.productError (draws _) (fun i ω x => f i (x - ω i)) (P m) L = 0) ∧
      ∑' m, AISafetyAtlas.Learning.ErrorOverAllBudgets.productError (draws _) (fun i ω x => f i (x - ω i)) (P (m + 1)) L ≤
        ∏ i ∈ range L, mean fun x => f i x ^ 2 := by
  have h : RandomFactors (draws (Fin n → ZMod 2)) (fun i ω x => f i (x - ω i)) fun i => mean fun x => f i x ^ 2 := by
    refine ⟨fun i => ?_, fun i x => ?_, ?_, fun i => ?_, fun i x => ?_⟩
    · exact (measurable_of_finite fun w : Fin n → ZMod 2 => fun x => f i (x - w)).comp (measurable_pi_apply i)
    · exact (MemLp.of_discrete (f := fun w : Fin n → ZMod 2 => f i (x - w)) (μ := uniformOn Set.univ)).comp_measurePreserving
        (measurePreserving_eval_infinitePi (fun _ : ℕ => uniformOn (Set.univ : Set (Fin n → ZMod 2))) i)
    · exact iIndepFun_infinitePi (X := fun i (w : Fin n → ZMod 2) x => f i (x - w)) fun i => measurable_of_finite _
    · exact div_nonneg (sum_nonneg fun x _ => sq_nonneg _) (Nat.cast_nonneg _)
    · exact ((integral_draw i fun w => f i (x - w) ^ 2).trans (mean_shift (fun w => f i w ^ 2) x)).le
  obtain ⟨P, hP, -, h0, -, ht, -⟩ := AISafetyAtlas.Learning.ErrorOverAllBudgets.exists_estimates h (fun i g x y => by
    rw [integral_draw i fun w => f i (x + g - w) * f i (y + g - w), integral_draw i fun w => f i (x - w) * f i (y - w), mean, mean,
      ← Equiv.sum_comp (Equiv.addRight g)]
    simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub]) L
  exact ⟨P, hP, h0, ht.trans (AISafetyAtlas.Learning.ErrorOverAllBudgets.sampleError_le h L)⟩

/-- A clause on the bits in `S`: it fails exactly for the inputs that agree with the pattern `s` there. -/
@[expose] public def clause {n : ℕ} (S : Finset (Fin n)) (s x : Fin n → ZMod 2) : ℝ := if ∀ j ∈ S, x j = s j then 0 else 1

private theorem mean_clause {n : ℕ} (S : Finset (Fin n)) : (mean fun x => clause S 0 x ^ 2) = 1 - (1 / 2) ^ #S := by
  have e (x : Fin n → ZMod 2) : clause S 0 x ^ 2 = 1 - ∏ j, if j ∈ S then (if x j = 0 then (1 : ℝ) else 0) else 1 := by
    rw [prod_ite_mem, univ_inter, prod_ite_zero, clause]
    simp only [Pi.zero_apply, prod_const_one]
    split_ifs <;> simp
  have t (j : Fin n) : ∑ a : ZMod 2, (if j ∈ S then (if a = 0 then (1 : ℝ) else 0) else 1) = 2 * if j ∈ S then 1 / 2 else 1 := by
    split_ifs <;> simp [ZMod.card]
  have c : (Fintype.card (Fin n → ZMod 2) : ℝ) = 2 ^ n := by simp [ZMod.card]
  have q := (Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (ZMod 2))) fun j a => if j ∈ S then (if a = 0 then (1 : ℝ) else 0) else 1).symm
  rw [Fintype.piFinset_univ] at q
  simp only [mean, e, sum_sub_distrib, q, t, prod_mul_distrib]
  rw [prod_ite_mem, univ_inter, prod_const, prod_const, sum_const, card_univ, card_univ, nsmul_eq_mul, c, Fintype.card_fin]
  field_simp

/-- **Formulas with random signs.** Clause `i` looks at the bits in `S i` and fails for one random pattern of them. The share of all inputs that meet the
first `k` clauses is found with a mean squared error of at most `∏ (1 - 2 ^ (-|S i|)) / (m + 1)`, however many clauses there are. -/
public theorem random_signs {n : ℕ} (S : ℕ → Finset (Fin n)) (k m : ℕ) :
    ∃ P : ℕ → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ, (∀ i, (P i).transpose = P i ∧ P i * P i = P i ∧ (P i).rank ≤ m) ∧
      ∫ ω, (mean (∏ i ∈ range k, clause (S i) (ω i)) - mean (productEstimate (fun i => clause (S i) (ω i)) P k)) ^ 2 ∂draws (Fin n → ZMod 2) ≤
        (∏ i ∈ range k, (1 - (1 / 2 : ℝ) ^ #(S i))) / (m + 1) := by
  obtain ⟨P, hP, e⟩ := random_shift (fun i => clause (S i) (0 : Fin n → ZMod 2)) k m
  have c (i : ℕ) (w : Fin n → ZMod 2) : (fun x => clause (S i) 0 (x - w)) = clause (S i) w := by
    funext x; simp only [clause, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
  have c' (ω : ℕ → Fin n → ZMod 2) : (fun i x => clause (S i) 0 (x - ω i)) = fun i => clause (S i) (ω i) := funext fun i => c i (ω i)
  simp only [c, c', mean_clause] at e
  exact ⟨P, hP, e⟩

private theorem factors_of_patterns {n : ℕ} (S : ℕ → Finset (Fin n)) (ν : ℕ → Measure (Fin n → ZMod 2)) [∀ i, IsProbabilityMeasure (ν i)] {b : ℕ → ℝ}
    (hb : ∀ i (x : Fin n → ZMod 2), (ν i).real {s : Fin n → ZMod 2 | ¬ ∀ j ∈ S i, x j = s j} ≤ b i) :
    RandomFactors (Measure.infinitePi ν) (fun i (ω : ℕ → Fin n → ZMod 2) => clause (S i) (ω i)) b := by
  refine ⟨fun i => ?_, fun i x => ?_, ?_, fun i => measureReal_nonneg.trans (hb i 0), fun i x => ?_⟩
  · exact (measurable_of_finite fun s : Fin n → ZMod 2 => clause (S i) s).comp (measurable_pi_apply i)
  · exact (MemLp.of_discrete (f := fun s : Fin n → ZMod 2 => clause (S i) s x) (μ := ν i)).comp_measurePreserving (measurePreserving_eval_infinitePi ν i)
  · exact iIndepFun_infinitePi (X := fun i (s : Fin n → ZMod 2) => clause (S i) s) fun i => measurable_of_finite _
  · have h := measurePreserving_eval_infinitePi ν i
    have g : Measurable fun s : Fin n → ZMod 2 => clause (S i) s x ^ 2 := measurable_of_finite _
    refine le_trans (le_of_eq ?_) (hb i x)
    have e : (fun s : Fin n → ZMod 2 => clause (S i) s x ^ 2) = Set.indicator {s | ¬ ∀ j ∈ S i, x j = s j} 1 := by
      funext s
      by_cases c : ∀ j ∈ S i, x j = s j
      · rw [Set.indicator_of_notMem (by simpa using c), clause, ite_pow, if_pos c]; norm_num
      · rw [Set.indicator_of_mem (by exact c), clause, ite_pow, if_neg c]; norm_num
    rw [← integral_map (φ := fun ω : ℕ → Fin n → ZMod 2 => ω i) h.measurable.aemeasurable (f := fun s => clause (S i) s x ^ 2) g.aestronglyMeasurable,
      show Measure.map (fun ω : ℕ → Fin n → ZMod 2 => ω i) _ = _ from h.map_eq, e]
    exact integral_indicator_one (Set.toFinite _).measurableSet

/-- **Without symmetry.** The patterns are still independent, but some are more likely than others, in any way (`ν i` is the law of the `i`-th). If each
input meets clause `i` with a chance of at most `b i`, the share is found with a mean squared error of at most `k ∏ b / (m + 1)`. -/
public theorem any_patterns {n : ℕ} (S : ℕ → Finset (Fin n)) (ν : ℕ → Measure (Fin n → ZMod 2)) [∀ i, IsProbabilityMeasure (ν i)] {b : ℕ → ℝ}
    (hb : ∀ i (x : Fin n → ZMod 2), (ν i).real {s : Fin n → ZMod 2 | ¬ ∀ j ∈ S i, x j = s j} ≤ b i) (k m : ℕ) :
    ∃ P : ℕ → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ, (∀ i, (P i).transpose = P i ∧ P i * P i = P i ∧ (P i).rank ≤ m) ∧
      ∫ ω, (mean (∏ i ∈ range k, clause (S i) (ω i)) - mean (productEstimate (fun i => clause (S i) (ω i)) P k)) ^ 2 ∂Measure.infinitePi ν ≤
        k * ((∏ i ∈ range k, b i) / (m + 1)) :=
  exists_product_estimate (factors_of_patterns S ν hb) k m

/-- **Without symmetry and without the factor `k`.** The same formulas as in `any_patterns`: with projections that fit the state, the mean squared error is at most
`∏ b / (m + 1)`, however many clauses there are. -/
public theorem any_patterns_of_moment {n : ℕ} (S : ℕ → Finset (Fin n)) (ν : ℕ → Measure (Fin n → ZMod 2)) [∀ i, IsProbabilityMeasure (ν i)] {b : ℕ → ℝ}
    (hb : ∀ i (x : Fin n → ZMod 2), (ν i).real {s : Fin n → ZMod 2 | ¬ ∀ j ∈ S i, x j = s j} ≤ b i) (k m : ℕ) :
    ∃ P : ℕ → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ, (∀ i, P i * P i = P i ∧ (P i).rank ≤ m) ∧
      ∫ ω, (mean (∏ i ∈ range k, clause (S i) (ω i)) - mean (productEstimate (fun i => clause (S i) (ω i)) P k)) ^ 2 ∂Measure.infinitePi ν ≤
        (∏ i ∈ range k, b i) / (m + 1) :=
  exists_product_estimate_of_moment (factors_of_patterns S ν hb) k m

/-- **Random permanents.** Let the columns `A 0, …, A (n - 1)` be independent, with entries whose mean squares are at most `b j`. The permanent divided by `n!` is the mean
over all permutations of a product of `n` random functions, so it is found with a mean squared error of at most `∏ b / (m + 1)`. The entries of a column may depend on each
other, and the laws of the columns may differ. -/
public theorem random_permanent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {A : ℕ → Ω → Fin n → ℝ} {b : ℕ → ℝ}
    (hm : ∀ j, Measurable (A j)) (hA : ∀ j i, MemLp (fun ω => A j ω i) 2 μ) (hi : iIndepFun A μ) (hb : ∀ j i, ∫ ω, A j ω i ^ 2 ∂μ ≤ b j) (m : ℕ) :
    ∃ P : ℕ → Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ, (∀ i, P i * P i = P i ∧ (P i).rank ≤ m) ∧
      ∫ ω, ((Matrix.of fun i j : Fin n => A j ω i).permanent / (n.factorial : ℝ) -
        mean (productEstimate (fun j σ => A j ω (σ (Fin.ofNat n j))) P n)) ^ 2 ∂μ ≤ (∏ j ∈ range n, b j) / (m + 1) := by
  have md (j : ℕ) : Measurable fun (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) => a (σ (Fin.ofNat n j)) := by fun_prop
  have h : RandomFactors μ (fun j ω (σ : Equiv.Perm (Fin n)) => A j ω (σ (Fin.ofNat n j))) b :=
    ⟨fun j => (md j).comp (hm j), fun j σ => hA j _, hi.comp (fun j (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) => a (σ (Fin.ofNat n j))) md,
      fun j => (integral_nonneg fun ω => sq_nonneg _).trans (hb j 0), fun j σ => hb j _⟩
  obtain ⟨P, hP, e⟩ := exists_product_estimate_of_moment h n m
  refine ⟨P, hP, (le_of_eq ?_).trans e⟩
  congr 1; funext ω; congr 2
  simp only [mean, Matrix.permanent, Matrix.of_apply, Fintype.card_perm, Fintype.card_fin, Finset.prod_apply]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [← Fin.prod_univ_eq_prod_range (fun j => A j ω (σ (Fin.ofNat n j))) n]
  exact prod_congr rfl fun j _ => by simp

/-- **One simplification of a state with correlated parts.** The second moments are `2, 1, 1, 1`, and the later steps weigh the first direction three times as much as the
second. One direction is kept, the rest is uncorrelated with it, and the weighted loss is at most twice the mean squared length that is removed. -/
public theorem split_correlated : ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P * P = P ∧ P.rank ≤ 1 ∧ P * !![2, 1; 1, 1] = !![2, 1; 1, 1] * P.transpose ∧
    (Matrix.diagonal ![3, 1] * ((1 - P) * !![2, 1; 1, 1])).trace ≤ 2 * ((1 - P) * !![2, 1; 1, 1]).trace := by
  have hS : (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)
    convert this using 1
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hW : (Matrix.diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> norm_num
  obtain ⟨P, h1, h2, h3, h4⟩ := exists_split hS hW 1
  refine ⟨P, h1, h2, h3, h4.trans (le_of_eq ?_)⟩
  congr 1; norm_num [Matrix.trace_diagonal, Fin.sum_univ_two]

/-- **Any clauses, compared with sampling.** If every input meets each clause with a positive chance, `m + 1` times the mean squared error is at most the mean share of inputs
that meet all clauses (a product of zeros and ones is its own square). The patterns may have any laws. -/
public theorem any_patterns_le_sampling {n : ℕ} (S : ℕ → Finset (Fin n)) (ν : ℕ → Measure (Fin n → ZMod 2)) [∀ i, IsProbabilityMeasure (ν i)]
    (pos : ∀ i (x : Fin n → ZMod 2), 0 < ∫ ω : ℕ → Fin n → ZMod 2, clause (S i) (ω i) x ^ 2 ∂Measure.infinitePi ν) (k m : ℕ) :
    ∃ P : ℕ → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ, (∀ i, P i * P i = P i ∧ (P i).rank ≤ m) ∧
      ∫ ω, (mean (∏ i ∈ range k, clause (S i) (ω i)) - mean (productEstimate (fun i => clause (S i) (ω i)) P k)) ^ 2 ∂Measure.infinitePi ν ≤
        (∫ ω : ℕ → Fin n → ZMod 2, mean (∏ i ∈ range k, clause (S i) (ω i)) ∂Measure.infinitePi ν) / (m + 1) := by
  have h := factors_of_patterns S ν (b := fun _ => 1) fun _ _ => measureReal_le_one
  obtain ⟨P, hP, e⟩ := exists_product_estimate_le_sampling h.measurable h.memLp h.indep pos k m
  refine ⟨P, hP, e.trans (le_of_eq ?_)⟩
  congr 2; funext ω; congr 1; funext x
  rw [Finset.prod_apply, ← Finset.prod_pow]
  refine prod_congr rfl fun i _ => ?_
  simp only [clause]; split_ifs <;> norm_num

/-- **Any clauses, by fixed inputs.** The patterns may depend on each other in any way. One projection that reads at most `m` inputs, used after each clause, has a mean squared error of at most
the mean share of inputs that meet all clauses, less its mean square, divided by `m`. -/
public theorem any_patterns_of_inputs {n : ℕ} (S : ℕ → Finset (Fin n)) (ν : Measure (ℕ → Fin n → ZMod 2)) [IsProbabilityMeasure ν] (k : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ P : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ, P * P = P ∧ P.rank ≤ m ∧
      ∫ ω, (mean (∏ i ∈ range k, clause (S i) (ω i)) - mean (productEstimate (fun i => clause (S i) (ω i)) (fun _ => P) k)) ^ 2 ∂ν ≤
        (∫ ω, mean (∏ i ∈ range k, clause (S i) (ω i)) ∂ν - ∫ ω, mean (∏ i ∈ range k, clause (S i) (ω i)) ^ 2 ∂ν) / m := by
  have me (i : ℕ) (x : Fin n → ZMod 2) : Measurable fun ω : ℕ → Fin n → ZMod 2 => clause (S i) (ω i) x :=
    (measurable_of_finite fun s : Fin n → ZMod 2 => clause (S i) s x).comp (measurable_pi_apply i)
  have b (i : ℕ) (s x : Fin n → ZMod 2) : clause (S i) s x = 0 ∨ clause (S i) s x = 1 := by simp only [clause]; split_ifs <;> simp
  have q (ω : ℕ → Fin n → ZMod 2) (x) : (∏ i ∈ range k, clause (S i) (ω i) x) ^ 2 = ∏ i ∈ range k, clause (S i) (ω i) x := by
    rw [← Finset.prod_pow]; exact prod_congr rfl fun i _ => by rcases b i (ω i) x with h | h <;> simp [h]
  obtain ⟨P, h1, h2, h3⟩ := exists_product_estimate_of_inputs (μ := ν) (F := fun i ω => clause (S i) (ω i)) me k (fun x => by
    refine MemLp.of_bound (Finset.measurable_prod _ fun i _ => me i x).aestronglyMeasurable 1 (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (prod_nonneg fun i _ => by rcases b i (ω i) x with h | h <;> simp [h])]
    exact prod_le_one (fun i _ => by rcases b i (ω i) x with h | h <;> simp [h]) fun i _ => by rcases b i (ω i) x with h | h <;> simp [h]) hm
  refine ⟨P, h1, h2, h3.trans (le_of_eq ?_)⟩
  simp only [q]
  congr 3; funext ω; congr 1; funext x; rw [Finset.prod_apply]

/-- **Random halfspaces, with any laws.** For points from any law `π` and `k` halfspaces from any joint law, `m` fixed points estimate the share of points that lie in all halfspaces with a mean
squared error of at most the mean of `p (1 - p) / m`, where `p` is the share. This is the error of `m` random points, the baseline that J. Hilton's note sets for a method without sampling. -/
public theorem halfspaces {n k m : ℕ} (hm : 0 < m) (π : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure π]
    (ν : Measure (Fin k → EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ν] : ∃ x : Fin m → EuclideanSpace ℝ (Fin n),
    ∫ v, (π.real {y | ∀ i, 0 ≤ inner ℝ (v i) y} - ((univ.filter fun j => ∀ i, 0 ≤ inner ℝ (v i) (x j)).card : ℝ) / m) ^ 2 ∂ν ≤
      (∫ v, π.real {y | ∀ i, 0 ≤ inner ℝ (v i) y} * (1 - π.real {y | ∀ i, 0 ≤ inner ℝ (v i) y}) ∂ν) / m := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let A : Set ((Fin k → E) × E) := {p | ∀ i, 0 ≤ inner ℝ (p.1 i) p.2}
  have mA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (by fun_prop)
  let g : (Fin k → E) → E → ℝ := fun v y => if ∀ i, 0 ≤ inner ℝ (v i) y then 1 else 0
  have mg : Measurable (Function.uncurry g) := Measurable.ite mA measurable_const measurable_const
  have g2 : MemLp (Function.uncurry g) 2 (ν.prod π) := MemLp.of_bound mg.aestronglyMeasurable 1 (.of_forall fun p => by
    simp only [Function.uncurry, g]; split_ifs <;> simp)
  obtain ⟨x, hx⟩ := exists_inputs mg g2 hm
  have sq (v y) : g v y ^ 2 = g v y := by simp only [g]; split_ifs <;> simp
  have ms (v : Fin k → E) : MeasurableSet {y : E | ∀ i, 0 ≤ inner ℝ (v i) y} := measurable_prodMk_left mA
  have p (v : Fin k → E) : ∫ y, g v y ∂π = π.real {y | ∀ i, 0 ≤ inner ℝ (v i) y} := by
    rw [← integral_indicator_one (ms v)]; exact integral_congr_ae (.of_forall fun y => by simp [g, Set.indicator_apply])
  have mp : Measurable fun v : Fin k → E => π.real {y : E | ∀ i, 0 ≤ inner ℝ (v i) y} := by
    have e : (fun v : Fin k → E => π.real {y : E | ∀ i, 0 ≤ inner ℝ (v i) y}) = fun v => ∫ y, g v y ∂π := funext fun v => (p v).symm
    rw [e]; exact mg.stronglyMeasurable.integral_prod_right.measurable
  have ip : Integrable (fun v : Fin k → E => π.real {y : E | ∀ i, 0 ≤ inner ℝ (v i) y}) ν :=
    .of_bound mp.aestronglyMeasurable 1 (.of_forall fun v => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have iq : Integrable (fun v : Fin k → E => π.real {y : E | ∀ i, 0 ≤ inner ℝ (v i) y} ^ 2) ν :=
    .of_bound (mp.pow_const 2).aestronglyMeasurable 1 (.of_forall fun v => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ measureReal_nonneg measureReal_le_one)
  have cnt (v : Fin k → E) : ∑ j, g v (x j) = ((univ.filter fun j => ∀ i, 0 ≤ inner ℝ (v i) (x j)).card : ℝ) := by simp [g, sum_boole]
  have eqn : ∫ v, π.real {y | ∀ i, 0 ≤ inner ℝ (v i) y} * (1 - π.real {y | ∀ i, 0 ≤ inner ℝ (v i) y}) ∂ν =
      ∫ v, ∫ y, g v y ^ 2 ∂π ∂ν - ∫ v, (∫ y, g v y ∂π) ^ 2 ∂ν := by
    simp_rw [sq, p]
    rw [← integral_sub ip iq]
    exact integral_congr_ae (.of_forall fun v => by ring)
  refine ⟨x, ?_⟩
  rw [eqn]
  exact le_trans (le_of_eq (integral_congr_ae (.of_forall fun v => congrArg₂ (fun a b : ℝ => (a - b / m) ^ 2) (p v).symm (cnt v).symm))) hx

end AISafetyAtlas.Examples.Learning.StepwiseSimplification

module

public import AISafetyAtlas.Learning.StepwiseSimplification
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn

import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic

/-!
# Examples: simplify a long computation step by step

A formula is a list of `k` clauses over `n` bits. Clause `i` looks at the bits in `S i` and fails for exactly one pattern of them. Which bits a clause
looks at is fixed, in any way; which pattern fails is drawn at random. What share of all `2 ^ n` inputs meets all clauses?

* `random_shift` -- the hypotheses of the general theorem hold for any functions that are shifted at random.
* `random_signs` -- the share is found with a mean squared error of at most `∏ (1 - 2 ^ (-|S i|)) / (m + 1)` with states of `m` directions.
* `any_patterns` -- if some patterns are more likely than others, the bound has the number of clauses `k` as a factor.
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

/-- **Without symmetry.** The patterns are still independent, but some are more likely than others, in any way (`ν i` is the law of the `i`-th). If each
input meets clause `i` with a chance of at most `b i`, the share is found with a mean squared error of at most `k ∏ b / (m + 1)`. -/
public theorem any_patterns {n : ℕ} (S : ℕ → Finset (Fin n)) (ν : ℕ → Measure (Fin n → ZMod 2)) [∀ i, IsProbabilityMeasure (ν i)] {b : ℕ → ℝ}
    (hb : ∀ i (x : Fin n → ZMod 2), (ν i).real {s : Fin n → ZMod 2 | ¬ ∀ j ∈ S i, x j = s j} ≤ b i) (k m : ℕ) :
    ∃ P : ℕ → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ, (∀ i, (P i).transpose = P i ∧ P i * P i = P i ∧ (P i).rank ≤ m) ∧
      ∫ ω, (mean (∏ i ∈ range k, clause (S i) (ω i)) - mean (productEstimate (fun i => clause (S i) (ω i)) P k)) ^ 2 ∂Measure.infinitePi ν ≤
        k * ((∏ i ∈ range k, b i) / (m + 1)) := by
  refine exists_product_estimate (F := fun i (ω : ℕ → Fin n → ZMod 2) => clause (S i) (ω i))
    ⟨fun i => ?_, fun i x => ?_, ?_, fun i => measureReal_nonneg.trans (hb i 0), fun i x => ?_⟩ k m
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

end AISafetyAtlas.Examples.Learning.StepwiseSimplification

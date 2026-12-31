module

public import AISafetyAtlas.Learning.ErrorOverAllBudgets
public import AISafetyAtlas.Learning.ClauseSteps
public import AISafetyAtlas.Examples.Learning.StepwiseSimplification
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic

/-!
# Examples: the errors over all budgets for random formulas

A formula is a list of `L` clauses over `n` bits. Each clause looks at `k` bits and fails for exactly one pattern of them. Which bits it looks at and which pattern fails is
drawn at random. What share of all `2 ^ n` inputs meets all clauses?

* `random_formula` -- **the bits of each clause may be drawn by any law** on the sets of `k` bits, and the pattern is drawn evenly. The squared errors over all budgets add up to at most
  `(1 - 2 ^ (-k)) ^ L`.
* `random_formula_uniform` -- the sets of `k` bits are drawn evenly. This is the printed Theorem 5.1; its running time is in `random_formula_steps`.
* `random_formula_topParities` -- the same for the estimator of the source with its own sets: after each clause it keeps the `m` parities that weigh most in the clauses to come (Lemma 5.3).
* `random_formula_steps` -- **Theorem 5.1 with its running time**: the same estimator as a program with its steps counted (`ClauseSteps.estimate`), at most
  `10 m k L` steps for `L` clauses of `k` bits.
* `clause_parities` -- the clause on two bits that fails where both are set: mean `3 / 4`, and `-1 / 4` at the parity of both bits.
-/

namespace AISafetyAtlas.Examples.Learning.ErrorOverAllBudgets

open AISafetyAtlas.Learning.StepwiseSimplification AISafetyAtlas.Learning.ErrorOverAllBudgets StepwiseSimplification MeasureTheory ProbabilityTheory Finset

variable {n : ℕ}

/-- All sets of sets of bits are events. -/
public scoped instance : MeasurableSpace (Finset (Fin n)) := ⊤

private instance : MeasurableSingletonClass (Finset (Fin n)) := ⟨fun _ => trivial⟩

private instance : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n → ZMod 2))) := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Clause `i` draws its set of bits by the law `ρ i`, and evenly the pattern for which it fails. The clauses are independent. -/
public noncomputable def formulas (ρ : ℕ → Measure (Finset (Fin n))) : Measure (ℕ → Finset (Fin n) × (Fin n → ZMod 2)) :=
  Measure.infinitePi fun i => (ρ i).prod (uniformOn Set.univ)

variable {ρ : ℕ → Measure (Finset (Fin n))} [∀ i, IsProbabilityMeasure (ρ i)]

private instance : IsProbabilityMeasure (formulas ρ) := by unfold formulas; infer_instance

private theorem integral_clause (i : ℕ) (g : Finset (Fin n) → (Fin n → ZMod 2) → ℝ) : ∫ ω, g (ω i).1 (ω i).2 ∂formulas ρ = ∫ V, mean (g V) ∂ρ i := by
  have h := measurePreserving_eval_infinitePi (fun i => (ρ i).prod (uniformOn (Set.univ : Set (Fin n → ZMod 2)))) i
  have m : Measurable fun p : Finset (Fin n) × (Fin n → ZMod 2) => g p.1 p.2 := measurable_of_finite _
  rw [formulas, ← integral_map (φ := fun ω : ℕ → Finset (Fin n) × (Fin n → ZMod 2) => ω i) h.measurable.aemeasurable (f := fun p => g p.1 p.2) m.aestronglyMeasurable,
    show Measure.map (fun ω : ℕ → Finset (Fin n) × (Fin n → ZMod 2) => ω i) _ = _ from h.map_eq, integral_prod _ Integrable.of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only
  rw [integral_fintype Integrable.of_finite, mean, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
  simp; ring

private theorem mean_add (g : (Fin n → ZMod 2) → ℝ) (c : Fin n → ZMod 2) : mean (fun w => g (w - c)) = mean g := by
  rw [mean, mean]; congr 1; exact Equiv.sum_comp (Equiv.subRight c) g

private theorem clause_shift (S : Finset (Fin n)) (s x g : Fin n → ZMod 2) : clause S s (x + g) = clause S (s - g) x := by
  simp only [clause, Pi.add_apply, Pi.sub_apply, eq_sub_iff_add_eq]

private theorem mean_clause (S : Finset (Fin n)) (x : Fin n → ZMod 2) : (mean fun s => clause S s x ^ 2) = 1 - (1 / 2) ^ #S := by
  have e (s : Fin n → ZMod 2) : clause S s x ^ 2 = 1 - ∏ j, if j ∈ S then (if x j = s j then (1 : ℝ) else 0) else 1 := by
    rw [prod_ite_mem, univ_inter, prod_ite_zero, clause]
    simp only [prod_const_one]
    split_ifs <;> simp
  have t (j : Fin n) : ∑ a : ZMod 2, (if j ∈ S then (if x j = a then (1 : ℝ) else 0) else 1) = 2 * if j ∈ S then 1 / 2 else 1 := by
    split_ifs <;> simp [ZMod.card]
  have c : (Fintype.card (Fin n → ZMod 2) : ℝ) = 2 ^ n := by simp [ZMod.card]
  have q := (Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (ZMod 2))) fun j a => if j ∈ S then (if x j = a then (1 : ℝ) else 0) else 1).symm
  rw [Fintype.piFinset_univ] at q
  simp only [mean, e, sum_sub_distrib, q, t, prod_mul_distrib]
  rw [prod_ite_mem, univ_inter, prod_const, prod_const, sum_const, card_univ, card_univ, nsmul_eq_mul, c, Fintype.card_fin]
  field_simp

private theorem factors {k : ℕ} (size : ∀ i, ∀ᵐ V ∂ρ i, #V = k) :
    RandomFactors (formulas ρ) (fun i ω => clause (ω i).1 (ω i).2) fun _ => 1 - (1 / 2 : ℝ) ^ k := by
  refine ⟨fun i => ?_, fun i x => ?_, ?_, fun i => ?_, fun i x => ?_⟩
  · exact (measurable_of_finite fun p : Finset (Fin n) × (Fin n → ZMod 2) => clause p.1 p.2).comp (measurable_pi_apply i)
  · exact (MemLp.of_discrete (f := fun p : Finset (Fin n) × (Fin n → ZMod 2) => clause p.1 p.2 x) (μ := (ρ i).prod (uniformOn Set.univ))).comp_measurePreserving
      (measurePreserving_eval_infinitePi (fun i => (ρ i).prod (uniformOn (Set.univ : Set (Fin n → ZMod 2)))) i)
  · exact iIndepFun_infinitePi (X := fun _ (p : Finset (Fin n) × (Fin n → ZMod 2)) => clause p.1 p.2) fun _ => measurable_of_finite _
  · exact sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  · rw [integral_clause i fun V s => clause V s x ^ 2]
    simp only [mean_clause]
    rw [integral_congr_ae (g := fun _ => 1 - (1 / 2 : ℝ) ^ k) ((size i).mono fun V hV => by simp only [hV])]
    simp

private theorem shifted (i : ℕ) (g x y : Fin n → ZMod 2) :
    ∫ ω, clause (ω i).1 (ω i).2 (x + g) * clause (ω i).1 (ω i).2 (y + g) ∂formulas ρ = ∫ ω, clause (ω i).1 (ω i).2 x * clause (ω i).1 (ω i).2 y ∂formulas ρ := by
  rw [integral_clause i fun V s => clause V s (x + g) * clause V s (y + g), integral_clause i fun V s => clause V s x * clause V s y]
  simp only [clause_shift]
  exact integral_congr_ae (Filter.Eventually.of_forall fun V => mean_add (fun s => clause V s x * clause V s y) g)

/-- **The estimator of the source for random formulas** (Lemma 5.3). Start with the constant `1` and multiply by one clause at a time. After clause `i` keep the `m` parities whose mean square in the product of the later clauses is largest, with ties broken by a fixed order `t`. The coefficient at the
empty set of bits is the answer. Its squared errors for `m = 1, 2, …` add up to at most `(1 - 2 ^ (-k)) ^ L`, and from `m = 2 ^ n` on it is exact. -/
public theorem random_formula_topParities {k : ℕ} (size : ∀ i, ∀ᵐ V ∂ρ i, #V = k) (L : ℕ) {t : (Fin n → ZMod 2) → ℕ} (ht : Function.Injective t) :
    let c := fun i (ω : ℕ → Finset (Fin n) × (Fin n → ZMod 2)) => parityCoefficient (clause (ω i).1 (ω i).2)
    let e := fun m => ∫ ω, (mean (∏ i ∈ range L, clause (ω i).1 (ω i).2) - coefficients (fun i => c i ω) (fun i => topLabels (remaining (formulas ρ) c L i) t m) L 0) ^ 2 ∂formulas ρ
    (∀ m, 2 ^ n ≤ m → e m = 0) ∧ ∀ N, ∑ m ∈ range N, e (m + 1) ≤ (1 - (1 / 2 : ℝ) ^ k) ^ L := by
  intro c e
  have h := factors (ρ := ρ) size
  have le := sampleError_le h L
  rw [prod_const, card_range] at le
  obtain ⟨-, h0, h1⟩ := error_topParities h shifted L ht
  exact ⟨h0, fun N => (h1 N).trans le⟩

/-- The clause on two bits that fails where both are set has the mean `3 / 4`, and its coefficient at the parity of both bits is `-1 / 4`. -/
public theorem clause_parities :
    parityCoefficient (clause (univ : Finset (Fin 2)) 1) 0 = 3 / 4 ∧ parityCoefficient (clause (univ : Finset (Fin 2)) 1) 1 = -1 / 4 := by
  have e : clause (univ : Finset (Fin 2)) 1 = fun x => if ∀ j ∈ (univ : Finset (Fin 2)), x j = (1 : Fin 2 → ZMod 2) j then (0 : ℝ) else 1 := rfl
  have h1 : (1 : Fin 2 → ZMod 2) ≠ 0 := fun h => by simpa using congrFun h 0
  rw [e, AISafetyAtlas.Learning.ClauseSteps.parityCoefficient_clause, AISafetyAtlas.Learning.ClauseSteps.parityCoefficient_clause]
  have o (A : Fin 2 → ZMod 2) : AISafetyAtlas.Learning.ClauseSteps.outside univ A = 0 := funext fun j => by simp [AISafetyAtlas.Learning.ClauseSteps.outside]
  simp [o, AISafetyAtlas.Learning.ClauseSteps.inside, AISafetyAtlas.Learning.ClauseSteps.chi, h1]
  norm_num

/-- **Theorem 5.1 with its running time.** The estimator of `random_formula_topParities`, run as the program `ClauseSteps.estimate` with the sets fixed
beforehand: its squared errors add up over `m = 1, 2, …` to at most `(1 - 2 ^ (-k)) ^ L`, so each is at most `1 / m` of this, from `m = 2 ^ n` on it is exact, and on each formula whose
clauses look at at most `k ≥ 1` bits it takes at most `10 m k L` steps in the cost model of `Cslib.Algorithms.Lean.TimeM`. -/
public theorem random_formula_steps {k : ℕ} (size : ∀ i, ∀ᵐ V ∂ρ i, #V = k) (L : ℕ) {t : (Fin n → ZMod 2) → ℕ} (ht : Function.Injective t) :
    let c := fun i (ω : ℕ → Finset (Fin n) × (Fin n → ZMod 2)) => parityCoefficient (clause (ω i).1 (ω i).2)
    let A := fun m (ω : ℕ → Finset (Fin n) × (Fin n → ZMod 2)) =>
      AISafetyAtlas.Learning.ClauseSteps.estimate (fun i => (ω i).1) (fun i => (ω i).2) (fun i => topLabels (remaining (formulas ρ) c L i) t m) L
    let e := fun m => ∫ ω, (mean (∏ i ∈ range L, clause (ω i).1 (ω i).2) - (A m ω).ret 0) ^ 2 ∂formulas ρ
    (∀ m, 2 ^ n ≤ m → e m = 0) ∧ (∀ N, ∑ m ∈ range N, e (m + 1) ≤ (1 - (1 / 2 : ℝ) ^ k) ^ L) ∧ (∀ m, 0 < m → e m ≤ (1 - (1 / 2 : ℝ) ^ k) ^ L / m) ∧
      ∀ m ω, 1 ≤ m → 1 ≤ k → (∀ i < L, #(ω i).1 ≤ k) → (A m ω).time ≤ 10 * m * k * L := by
  intro c A e
  have hA (m : ℕ) (ω : ℕ → Finset (Fin n) × (Fin n → ZMod 2)) :
      (A m ω).ret 0 = coefficients (fun i => c i ω) (fun i => topLabels (remaining (formulas ρ) c L i) t m) L 0 := by
    simp only [A, AISafetyAtlas.Learning.ClauseSteps.estimate_ret]
    rfl
  have H := random_formula_topParities size L ht
  simp only at H
  have anti := (error_topParities (factors size) shifted L ht).1
  simp only at anti
  refine ⟨fun m hm => ?_, fun N => ?_, fun m m0 => ?_,
    fun m ω hm hk hV => AISafetyAtlas.Learning.ClauseSteps.estimate_time_le _ _ _ hm hk L hV fun i _ => card_topLabels_le _ ht m⟩
  · simp only [e, hA]; exact H.1 m hm
  · simp only [e, hA]; exact H.2 N
  · simp only [e, hA]
    rw [le_div_iff₀ (by exact_mod_cast m0), mul_comm]
    refine le_trans ?_ (H.2 m)
    calc _ = ∑ _j ∈ range m, ∫ ω, (mean (∏ i ∈ range L, clause (ω i).1 (ω i).2) -
          coefficients (fun i => c i ω) (fun i => topLabels (remaining (formulas ρ) c L i) t m) L 0) ^ 2 ∂formulas ρ := by simp
      _ ≤ _ := sum_le_sum fun j hj => anti (Nat.succ_le_of_lt (mem_range.1 hj))

/-- **Random formulas, with any law for the sets of bits.** Each of `L` clauses looks at `k` of the `n` bits. For each budget `m` there are projections of rank at most `m`, such that
the squared errors of the estimated share of inputs that meet all clauses add up over `m = 1, 2, …` to at most `(1 - 2 ^ (-k)) ^ L`, each is at most `1 / m` of this, and from `m = 2 ^ n` on
the estimate is exact. -/
public theorem random_formula {k : ℕ} (size : ∀ i, ∀ᵐ V ∂ρ i, #V = k) (L : ℕ) :
    ∃ P : ℕ → ℕ → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ, (∀ m i, (P m i).transpose = P m i ∧ P m i * P m i = P m i ∧ (P m i).rank ≤ m) ∧
      (∀ m, 2 ^ n ≤ m → productError (formulas ρ) (fun i ω => clause (ω i).1 (ω i).2) (P m) L = 0) ∧
      (Summable fun m => productError (formulas ρ) (fun i ω => clause (ω i).1 (ω i).2) (P (m + 1)) L) ∧
      ∑' m, productError (formulas ρ) (fun i ω => clause (ω i).1 (ω i).2) (P (m + 1)) L ≤ (1 - (1 / 2 : ℝ) ^ k) ^ L ∧
      ∀ m, 0 < m → productError (formulas ρ) (fun i ω => clause (ω i).1 (ω i).2) (P m) L ≤ (1 - (1 / 2 : ℝ) ^ k) ^ L / m := by
  have h := factors size
  have le := sampleError_le h L
  rw [prod_const, card_range] at le
  obtain ⟨P, hP, -, h0, hs, ht, hm⟩ := exists_estimates h shifted L
  exact ⟨P, hP, h0, hs, ht.trans le, fun m m0 => (hm m m0).trans (div_le_div_of_nonneg_right le (Nat.cast_nonneg m))⟩

/-- **The printed theorem:** each clause looks at `k` distinct bits that are drawn evenly from the `n` bits, for `k ≤ n`. -/
public theorem random_formula_uniform {k : ℕ} (hk : k ≤ n) (L : ℕ) :
    ∃ P : ℕ → ℕ → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ, (∀ m i, (P m i).transpose = P m i ∧ P m i * P m i = P m i ∧ (P m i).rank ≤ m) ∧
      (∀ m, 2 ^ n ≤ m → productError (formulas fun _ => uniformOn {V | #V = k}) (fun i ω => clause (ω i).1 (ω i).2) (P m) L = 0) ∧
      ∑' m, productError (formulas fun _ => uniformOn {V | #V = k}) (fun i ω => clause (ω i).1 (ω i).2) (P (m + 1)) L ≤ (1 - (1 / 2 : ℝ) ^ k) ^ L := by
  have ne : ({V | #V = k} : Set (Finset (Fin n))).Nonempty := by
    obtain ⟨V, -, hV⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k) (by simpa using hk)
    exact ⟨V, hV⟩
  have : IsProbabilityMeasure (uniformOn ({V | #V = k} : Set (Finset (Fin n)))) := isProbabilityMeasure_uniformOn (Set.toFinite _) ne
  obtain ⟨P, hP, h0, -, ht, -⟩ := random_formula (ρ := fun _ => uniformOn {V : Finset (Fin n) | #V = k}) (k := k)
    (fun _ => ProbabilityTheory.ae_cond_mem (Set.toFinite _).measurableSet) L
  exact ⟨P, hP, h0, ht⟩

end AISafetyAtlas.Examples.Learning.ErrorOverAllBudgets

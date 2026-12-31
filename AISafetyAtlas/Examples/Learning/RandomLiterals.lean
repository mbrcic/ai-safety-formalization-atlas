module

public import AISafetyAtlas.Learning.ExtremeDegrees
public import AISafetyAtlas.Learning.ClauseSteps
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic

/-!
# Examples: random clauses, with the lowest and highest degrees kept

A clause has `q` literals. Each is a bit, or its negation with probability one half. The bits are drawn by any law that treats all bits alike, for example each evenly and with replacement, or `q` distinct bits. What share of the `2 ^ n` inputs meets all `L` clauses?

* `random_literals` -- **keep the `m` parities of lowest and highest degree after each clause.** The mean squared error is at most `K (1 - 2 ^ (-q)) ^ L / m`, and the program takes at most `10 m q L` steps. The constant depends only on how far `log₂ m / n` is from `1`.
* `random_3cnf` -- **section 2.5 of Wu's note**: three literals drawn with replacement, an error of at most `K (7 / 8) ^ L / m`, at most `30 m L` steps, and tables with at most `m` entries.
* `distinct_literals` -- the same for `q` distinct bits.
* `skewed_literals` -- the laws of the bits may differ from clause to clause, as here, where every other clause has the same bit three times.
-/

namespace AISafetyAtlas.Examples.Learning.RandomLiterals

open AISafetyAtlas.Learning.StepwiseSimplification AISafetyAtlas.Learning.ErrorOverAllBudgets AISafetyAtlas.Learning.ExtremeDegrees AISafetyAtlas.Learning.ClauseSteps MeasureTheory ProbabilityTheory Finset

variable {n q : ℕ}

/-- The clause whose literal `a` looks at the bit `j a` and fails if this bit is `s a`. The clause fails if all its literals do. -/
@[expose] public def literalClause (j : Fin q → Fin n) (s : Fin q → ZMod 2) (x : Fin n → ZMod 2) : ℝ := if ∀ a, x (j a) = s a then 0 else 1

/-- The clause as input to the program: the bits it looks at and where it fails, or `none` if it has a bit and its negation. -/
@[expose] public noncomputable def compile (j : Fin q → Fin n) (s : Fin q → ZMod 2) : Option (Finset (Fin n) × (Fin n → ZMod 2)) :=
  open Classical in if ∀ a b, j a = j b → s a = s b then some (univ.image j, fun i => if h : ∃ a, j a = i then s h.choose else 0) else none

private theorem compile_value (j : Fin q → Fin n) (s : Fin q → ZMod 2) : clauseValue (compile j s) = literalClause j s := by
  classical
  funext x
  rw [compile, literalClause]
  split_ifs with h1 h2 h2
  · refine if_pos fun i hi => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 hi
    have ex : ∃ b, j b = j a := ⟨a, rfl⟩
    simp only
    rw [dif_pos ex, h1 _ _ ex.choose_spec, h2]
  · refine if_neg fun h => h2 fun a => ?_
    have ex : ∃ b, j b = j a := ⟨a, rfl⟩
    have := h (j a) (mem_image_of_mem j (mem_univ a))
    simp only at this
    rw [this, dif_pos ex, h1 _ _ ex.choose_spec]
  · exact absurd (fun a b e => by rw [← h2 a, ← h2 b, e]) h1
  · rfl

private theorem compile_card (j : Fin q → Fin n) (s : Fin q → ZMod 2) : ∀ p ∈ compile j s, #p.1 ≤ q := by
  classical
  intro p hp
  rw [compile] at hp
  split_ifs at hp
  · obtain rfl := Option.mem_some_iff.1 hp
    exact card_image_le.trans_eq (by simp)
  · simp at hp

private instance : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin q → ZMod 2))) := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Clause `i` draws its bits by the law `τ i`, and evenly the signs. The clauses are independent. -/
public noncomputable def literals (τ : ℕ → Measure (Fin q → Fin n)) : Measure (ℕ → (Fin q → Fin n) × (Fin q → ZMod 2)) :=
  Measure.infinitePi fun i => (τ i).prod (uniformOn Set.univ)

variable {τ : ℕ → Measure (Fin q → Fin n)} [∀ i, IsProbabilityMeasure (τ i)]

public instance : IsProbabilityMeasure (literals τ) := by unfold literals; infer_instance

private theorem integral_literals (i : ℕ) (g : (Fin q → Fin n) → (Fin q → ZMod 2) → ℝ) : ∫ ω, g (ω i).1 (ω i).2 ∂literals τ = ∫ j, mean (g j) ∂τ i := by
  have h := measurePreserving_eval_infinitePi (fun i => (τ i).prod (uniformOn (Set.univ : Set (Fin q → ZMod 2)))) i
  have m : Measurable fun p : (Fin q → Fin n) × (Fin q → ZMod 2) => g p.1 p.2 := measurable_of_finite _
  rw [literals, ← integral_map (φ := fun ω : ℕ → (Fin q → Fin n) × (Fin q → ZMod 2) => ω i) h.measurable.aemeasurable (f := fun p => g p.1 p.2) m.aestronglyMeasurable,
    show Measure.map (fun ω : ℕ → (Fin q → Fin n) × (Fin q → ZMod 2) => ω i) _ = _ from h.map_eq, integral_prod _ Integrable.of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only
  rw [integral_fintype Integrable.of_finite, mean, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
  simp; ring

private theorem mean_sq_literal (j : Fin q → Fin n) (x : Fin n → ZMod 2) : (mean fun s => literalClause j s x ^ 2) = 1 - (1 / 2) ^ q := by
  have e (s : Fin q → ZMod 2) : literalClause j s x ^ 2 = 1 - if (fun a => x (j a)) = s then 1 else 0 := by
    simp only [literalClause, funext_iff]; split_ifs <;> simp
  have c : (Fintype.card (Fin q → ZMod 2) : ℝ) = 2 ^ q := by simp [ZMod.card]
  simp only [mean, e, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul, mul_one, c]
  rw [sub_div, div_self (by positivity), one_div_pow]

private theorem factors : RandomFactors (literals τ) (fun i ω => literalClause (ω i).1 (ω i).2) fun _ => 1 - (1 / 2 : ℝ) ^ q := by
  refine ⟨fun i => ?_, fun i x => ?_, ?_, fun i => ?_, fun i x => ?_⟩
  · exact (measurable_of_finite fun p : (Fin q → Fin n) × (Fin q → ZMod 2) => literalClause p.1 p.2).comp (measurable_pi_apply i)
  · exact (MemLp.of_discrete (f := fun p : (Fin q → Fin n) × (Fin q → ZMod 2) => literalClause p.1 p.2 x) (μ := (τ i).prod (uniformOn Set.univ))).comp_measurePreserving
      (measurePreserving_eval_infinitePi (fun i => (τ i).prod (uniformOn (Set.univ : Set (Fin q → ZMod 2)))) i)
  · exact iIndepFun_infinitePi (X := fun _ (p : (Fin q → Fin n) × (Fin q → ZMod 2)) => literalClause p.1 p.2) fun _ => measurable_of_finite _
  · exact sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  · rw [integral_literals i fun j s => literalClause j s x ^ 2]
    simp [mean_sq_literal]

private theorem flipped (i : ℕ) (g x y : Fin n → ZMod 2) :
    ∫ ω, literalClause (ω i).1 (ω i).2 (x + g) * literalClause (ω i).1 (ω i).2 (y + g) ∂literals τ = ∫ ω, literalClause (ω i).1 (ω i).2 x * literalClause (ω i).1 (ω i).2 y ∂literals τ := by
  rw [integral_literals i fun j s => literalClause j s (x + g) * literalClause j s (y + g), integral_literals i fun j s => literalClause j s x * literalClause j s y]
  refine integral_congr_ae (Filter.Eventually.of_forall fun j => ?_)
  have e (s : Fin q → ZMod 2) (z : Fin n → ZMod 2) : literalClause j s (z + g) = literalClause j (s - g ∘ j) z := by
    simp only [literalClause, Pi.add_apply, Pi.sub_apply, Function.comp_apply, eq_sub_iff_add_eq]
  simp only [e, mean]
  congr 1
  exact Equiv.sum_comp (Equiv.subRight (g ∘ j)) fun s => literalClause j s x * literalClause j s y

private theorem moved (inv : ∀ i (σ : Equiv.Perm (Fin n)), (τ i).map (fun j => σ ∘ j) = τ i) (i : ℕ) (σ : Equiv.Perm (Fin n)) (x y : Fin n → ZMod 2) :
    ∫ ω, literalClause (ω i).1 (ω i).2 (x ∘ σ) * literalClause (ω i).1 (ω i).2 (y ∘ σ) ∂literals τ = ∫ ω, literalClause (ω i).1 (ω i).2 x * literalClause (ω i).1 (ω i).2 y ∂literals τ := by
  rw [integral_literals i fun j s => literalClause j s (x ∘ σ) * literalClause j s (y ∘ σ), integral_literals i fun j s => literalClause j s x * literalClause j s y]
  conv_rhs => rw [← inv i σ]
  rw [integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  rfl

/-- **Random clauses, with the lowest and highest degrees kept.** Each clause has `q` literals. Their bits are drawn by any law that does not change if the bits are renamed, and each literal is negated with probability one half. After each clause the program keeps `m ≤ 2 ^ ((1 - δ) n)` parities of lowest and highest degree.
Its mean squared error is at most `K (1 - 2 ^ (-q)) ^ L / m` with a constant `K` that depends on `δ` only, and it takes at most `10 m q L` steps in the cost model of `Cslib.Algorithms.Lean.TimeM`. -/
public theorem random_literals {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ (n q : ℕ) (τ : ℕ → Measure (Fin q → Fin n)) [∀ i, IsProbabilityMeasure (τ i)],
    (∀ i (σ : Equiv.Perm (Fin n)), (τ i).map (fun j => σ ∘ j) = τ i) → ∀ (L m : ℕ) (C : ℕ → Finset (Fin n → ZMod 2)), 0 < m → (m : ℝ) ≤ 2 ^ ((1 - δ) * n) → (∀ i < L, Extreme (C i) ∧ #(C i) = m) →
      let A := fun ω : ℕ → (Fin q → Fin n) × (Fin q → ZMod 2) => estimateFormula (fun i => compile (ω i).1 (ω i).2) C L
      ∫ ω, (mean (∏ i ∈ range L, literalClause (ω i).1 (ω i).2) - (A ω).ret 0) ^ 2 ∂literals τ ≤ K * (1 - (1 / 2 : ℝ) ^ q) ^ L / m ∧
        (1 ≤ q → ∀ ω, (A ω).time ≤ 10 * m * q * L) := by
  obtain ⟨K, K0, hK⟩ := error_extreme hδ
  refine ⟨K, K0, fun n q τ _ inv L m C m0 small hC => ?_⟩
  intro A
  refine ⟨?_, fun hq ω => ?_⟩
  · have := hK n (factors (τ := τ)) flipped (moved inv) L C m0 fun i hi => ⟨(hC i hi).1, (hC i hi).2.ge, by rw [(hC i hi).2]; exact small⟩
    rw [prod_const, card_range] at this
    simp only [A, estimateFormula_ret, compile_value]
    exact this.trans_eq (by ring)
  · exact estimateFormula_time_le _ C m0 hq L (fun i _ => compile_card _ _) fun i hi => (hC i hi).2.le

private theorem uniform_inv (P : Set (Fin q → Fin n)) (σ : Equiv.Perm (Fin n)) (hP : ∀ j, σ ∘ j ∈ P ↔ j ∈ P) : (uniformOn P).map (fun j => σ ∘ j) = uniformOn P := by
  have m : Measurable fun j : Fin q → Fin n => σ ∘ j := measurable_of_finite _
  have inj : Function.Injective fun j : Fin q → Fin n => σ ∘ j := fun a b h => funext fun i => σ.injective (congrFun h i)
  ext s hs
  rw [Measure.map_apply m hs, uniformOn, cond_apply (Set.toFinite _).measurableSet, cond_apply (Set.toFinite _).measurableSet]
  congr 1
  have e : P ∩ s = (fun j : Fin q → Fin n => σ ∘ j) '' (P ∩ (fun j => σ ∘ j) ⁻¹' s) := by
    ext j
    refine ⟨fun ⟨h1, h2⟩ => ⟨σ.symm ∘ j, ⟨(hP _).1 ?_, ?_⟩, ?_⟩, ?_⟩
    · rwa [← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp]
    · change σ ∘ (σ.symm ∘ j) ∈ s
      rwa [← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp]
    · change σ ∘ (σ.symm ∘ j) = j
      rw [← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp]
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      exact ⟨(hP i).2 h1, h2⟩
  rw [e, Measure.count_injective_image inj]

/-- **Section 2.5 of Wu's note.** `L` clauses of three literals, whose bits are drawn evenly from `n ≥ 1` bits with replacement, each negated with probability one half. For each `m ≤ 2 ^ ((1 - δ) n)` there is a set of `m` parities of lowest and highest degree. With every such set the mean squared error is at most `K (7 / 8) ^ L / m`,
the program takes at most `30 m L` steps, and after each clause it holds at most `m` coefficients. -/
public theorem random_3cnf {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (L m : ℕ), 0 < m → (m : ℝ) ≤ 2 ^ ((1 - δ) * n) →
    (∃ C : Finset (Fin n → ZMod 2), Extreme C ∧ #C = m) ∧ ∀ C : Finset (Fin n → ZMod 2), Extreme C → #C = m →
      let A := fun (ω : ℕ → (Fin 3 → Fin n) × (Fin 3 → ZMod 2)) i => estimateFormula (fun i => compile (ω i).1 (ω i).2) (fun _ => C) i
      ∫ ω, (mean (∏ i ∈ range L, literalClause (ω i).1 (ω i).2) - (A ω L).ret 0) ^ 2 ∂literals (fun _ => uniformOn Set.univ) ≤ K * (7 / 8 : ℝ) ^ L / m ∧
        (∀ ω, (A ω L).time ≤ 30 * m * L) ∧ ∀ ω i, #{T | (A ω (i + 1)).ret T ≠ 0} ≤ m := by
  obtain ⟨K, K0, hK⟩ := random_literals hδ
  refine ⟨K, K0, fun n hn L m m0 small => ⟨?_, fun C hC cC => ?_⟩⟩
  · obtain ⟨C, c, h⟩ := exists_extreme n (m := m) (by
      have : (m : ℝ) ≤ 2 ^ (n : ℝ) := small.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
      rw [Real.rpow_natCast] at this; exact_mod_cast this)
    exact ⟨C, h, c⟩
  · intro A
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 3 → Fin n))) := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    obtain ⟨h1, h2⟩ := hK n 3 (fun _ => uniformOn Set.univ) (fun _ σ => uniform_inv _ σ fun j => by simp) L m (fun _ => C) m0 small fun _ _ => ⟨hC, cC⟩
    refine ⟨h1.trans_eq (by norm_num), fun ω => (h2 (by norm_num) ω).trans_eq (by ring), fun ω i => ?_⟩
    exact ((table_sizes _ _).2 i).trans_eq cC

/-- The same for `q ≤ n` distinct bits, drawn evenly. -/
public theorem distinct_literals {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ (n q : ℕ), q ≤ n → ∀ (L m : ℕ) (C : Finset (Fin n → ZMod 2)), 0 < m → (m : ℝ) ≤ 2 ^ ((1 - δ) * n) → Extreme C → #C = m →
    ∫ ω, (mean (∏ i ∈ range L, literalClause (ω i).1 (ω i).2) - (estimateFormula (fun i => compile (ω i).1 (ω i).2) (fun _ => C) L).ret 0) ^ 2
      ∂literals (fun _ => uniformOn {j : Fin q → Fin n | Function.Injective j}) ≤ K * (1 - (1 / 2 : ℝ) ^ q) ^ L / m := by
  obtain ⟨K, K0, hK⟩ := random_literals hδ
  refine ⟨K, K0, fun n q hq L m C m0 small hC cC => ?_⟩
  have : IsProbabilityMeasure (uniformOn {j : Fin q → Fin n | Function.Injective j}) := isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨Fin.castLE hq, Fin.castLE_injective hq⟩
  exact (hK n q (fun _ => uniformOn {j | Function.Injective j}) (fun _ σ => uniform_inv _ σ fun j => σ.injective.of_comp_iff j) L m (fun _ => C) m0 small fun _ _ => ⟨hC, cC⟩).1

/-- A case outside print: the clauses at even places look at three bits drawn with replacement, and those at odd places at one bit three times. Their literals disagree with probability `3 / 4`, and the clause is then met by every input. The mean squared error is still at most `K (7 / 8) ^ L / m`. -/
public theorem skewed_literals {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (L m : ℕ) (C : Finset (Fin n → ZMod 2)), 0 < m → (m : ℝ) ≤ 2 ^ ((1 - δ) * n) → Extreme C → #C = m →
    ∫ ω, (mean (∏ i ∈ range L, literalClause (ω i).1 (ω i).2) - (estimateFormula (fun i => compile (ω i).1 (ω i).2) (fun _ => C) L).ret 0) ^ 2
      ∂literals (fun i => uniformOn (if i % 2 = 0 then Set.univ else {j : Fin 3 → Fin n | ∀ a b, j a = j b})) ≤ K * (7 / 8 : ℝ) ^ L / m := by
  obtain ⟨K, K0, hK⟩ := random_literals hδ
  refine ⟨K, K0, fun n hn L m C m0 small hC cC => ?_⟩
  have (i : ℕ) : IsProbabilityMeasure (uniformOn (if i % 2 = 0 then Set.univ else {j : Fin 3 → Fin n | ∀ a b, j a = j b})) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨fun _ => ⟨0, hn⟩, by split_ifs <;> simp⟩
  have := (hK n 3 (fun i => uniformOn (if i % 2 = 0 then Set.univ else {j : Fin 3 → Fin n | ∀ a b, j a = j b})) (fun i σ => uniform_inv _ σ fun j => by split_ifs <;> simp) L m (fun _ => C) m0 small fun _ _ => ⟨hC, cC⟩).1
  exact this.trans_eq (by norm_num)

end AISafetyAtlas.Examples.Learning.RandomLiterals

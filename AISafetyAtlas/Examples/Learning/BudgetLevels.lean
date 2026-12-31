module

public import AISafetyAtlas.Learning.BudgetLevels
public import AISafetyAtlas.Examples.Learning.StepwiseSimplification
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-!
# Examples: the errors over all budgets, without symmetry

* `any_rotations` -- a point is turned again and again, each time by a random rotation or reflection from any law. A weighted sum of the coordinates at the end is estimated.
* `any_formula` -- the share of inputs that meet a random formula, if the patterns that fail are drawn from any laws. Inputs may differ in how likely they are to pass, so there is no symmetry.
* `any_permanent` -- the permanent of a random matrix with independent columns.
-/

namespace AISafetyAtlas.Examples.Learning.BudgetLevels

open AISafetyAtlas.Learning.StepwiseSimplification AISafetyAtlas.Learning.BudgetLevels StepwiseSimplification MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Random rotations, any laws.** The point `v` goes through independent random orthogonal maps, and `q ⬝ᵥ x` is estimated for the end point `x`. The mean squared errors over all budgets add up to at most
`4 |q|² |v|²`, for any number of maps. -/
public theorem any_rotations {d : ℕ} {A : ℕ → Ω → Fin d → Fin d → ℝ} (hm : ∀ i, Measurable (A i)) (hi : iIndepFun A μ)
    (hA : ∀ i ω, Matrix.of (A i ω) ∈ Matrix.orthogonalGroup (Fin d) ℝ) (q v : Fin d → ℝ) (k : ℕ) :
    ∃ P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ, (∀ m i, P m i * P m i = P m i ∧ (P m i).rank ≤ m) ∧
      ∀ M, ∑ m ∈ range M, ∫ ω, (q ⬝ᵥ (run (fun i => A i ω) v k - simplified (fun i => A i ω) (P (m + 1)) v k)) ^ 2 ∂μ ≤ 4 * ((q ⬝ᵥ q) * (v ⬝ᵥ v)) := by
  have h : RandomSteps μ A fun _ => 1 := by
    refine ⟨hm, fun i s t => ?_, hi, fun _ => zero_le_one, fun i x => le_of_eq ?_, fun i x => le_of_eq ?_⟩
    · exact MemLp.of_bound ((measurable_pi_apply t).comp ((measurable_pi_apply s).comp (hm i))).aestronglyMeasurable 1
        (.of_forall fun ω => entry_norm_bound_of_unitary (hA i ω) s t)
    · have e (ω : Ω) : (Matrix.of (A i ω)).transpose * Matrix.of (A i ω) = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 (hA i ω)
      simp [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, e]
    · have e (ω : Ω) : Matrix.of (A i ω) * (Matrix.of (A i ω)).transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 (hA i ω)
      simp [← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, e]
  have hQ : (Matrix.vecMulVec q q).PosSemidef := by simpa using Matrix.posSemidef_vecMulVec_self_star q
  obtain ⟨P, h1, -, -, h4⟩ := exists_simplifications h hQ k v
  refine ⟨P, h1, fun M => ?_⟩
  have e (x : Fin d → ℝ) : x ⬝ᵥ (Matrix.vecMulVec q q).mulVec x = (q ⬝ᵥ x) ^ 2 := by
    rw [Matrix.vecMulVec_mulVec]; simp [dotProduct_smul, dotProduct_comm x q, sq]
  have := h4 M
  simp only [meanError, e, Matrix.trace_vecMulVec, prod_const_one, one_mul] at this
  exact this

/-- **Any clauses, over all budgets.** Clause `i` looks at the bits in `S i` and fails for one pattern of them, drawn from any law `ν i`. If every input meets each clause with a positive chance, the mean squared errors
over all budgets add up to at most `4` times the mean share of inputs that meet all clauses, however many clauses there are. -/
public theorem any_formula {n : ℕ} (S : ℕ → Finset (Fin n)) (ν : ℕ → Measure (Fin n → ZMod 2)) [∀ i, IsProbabilityMeasure (ν i)]
    (pos : ∀ i (x : Fin n → ZMod 2), 0 < ∫ ω : ℕ → Fin n → ZMod 2, clause (S i) (ω i) x ^ 2 ∂Measure.infinitePi ν) (k : ℕ) :
    ∃ P : ℕ → ℕ → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ, (∀ m i, P m i * P m i = P m i ∧ (P m i).rank ≤ m) ∧
      ∀ M, ∑ m ∈ range M, ∫ ω, (mean (∏ i ∈ range k, clause (S i) (ω i)) - mean (productEstimate (fun i => clause (S i) (ω i)) (P (m + 1)) k)) ^ 2 ∂Measure.infinitePi ν ≤
        4 * ∫ ω : ℕ → Fin n → ZMod 2, mean (∏ i ∈ range k, clause (S i) (ω i)) ∂Measure.infinitePi ν := by
  obtain ⟨P, h1, -, -, h4⟩ := exists_product_estimates (μ := Measure.infinitePi ν) (F := fun i (ω : ℕ → Fin n → ZMod 2) => clause (S i) (ω i))
    (fun i => (measurable_of_finite fun s : Fin n → ZMod 2 => clause (S i) s).comp (measurable_pi_apply i))
    (fun i x => (MemLp.of_discrete (f := fun s : Fin n → ZMod 2 => clause (S i) s x) (μ := ν i)).comp_measurePreserving (measurePreserving_eval_infinitePi ν i))
    (iIndepFun_infinitePi (X := fun i (s : Fin n → ZMod 2) => clause (S i) s) fun i => measurable_of_finite _) pos k
  refine ⟨P, h1, fun M => (h4 M).trans (le_of_eq ?_)⟩
  congr 2; funext ω; congr 1; funext x
  rw [Finset.prod_apply, ← Finset.prod_pow]
  refine prod_congr rfl fun i _ => ?_
  simp only [clause]; split_ifs <;> norm_num

/-- **Random permanents, over all budgets.** The columns are independent, with entries whose mean squares are at most `b j`. The mean squared errors for the permanent divided by `n!` add up over all budgets to at most
`4 ∏ b`. The entries of a column may depend on each other, and the laws of the columns may differ. -/
public theorem any_permanent {n : ℕ} [NeZero n] {A : ℕ → Ω → Fin n → ℝ} {b : ℕ → ℝ}
    (hm : ∀ j, Measurable (A j)) (hA : ∀ j i, MemLp (fun ω => A j ω i) 2 μ) (hi : iIndepFun A μ) (hb : ∀ j i, ∫ ω, A j ω i ^ 2 ∂μ ≤ b j) :
    ∃ P : ℕ → ℕ → Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ, (∀ m i, P m i * P m i = P m i ∧ (P m i).rank ≤ m) ∧
      ∀ M, ∑ m ∈ range M, ∫ ω, ((Matrix.of fun i j : Fin n => A j ω i).permanent / (n.factorial : ℝ) -
        mean (productEstimate (fun j σ => A j ω (σ (Fin.ofNat n j))) (P (m + 1)) n)) ^ 2 ∂μ ≤ 4 * ∏ j ∈ range n, b j := by
  have md (j : ℕ) : Measurable fun (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) => a (σ (Fin.ofNat n j)) := by fun_prop
  have h : RandomFactors μ (fun j ω (σ : Equiv.Perm (Fin n)) => A j ω (σ (Fin.ofNat n j))) b :=
    ⟨fun j => (md j).comp (hm j), fun j σ => hA j _, hi.comp (fun j (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) => a (σ (Fin.ofNat n j))) md,
      fun j => (integral_nonneg fun ω => sq_nonneg _).trans (hb j 0), fun j σ => hb j _⟩
  obtain ⟨P, h1, -, -, h4⟩ := exists_product_estimates_of_bound h n
  refine ⟨P, h1, fun M => (le_of_eq (sum_congr rfl fun m _ => ?_)).trans (h4 M)⟩
  congr 1; funext ω; congr 2
  simp only [mean, Matrix.permanent, Matrix.of_apply, Fintype.card_perm, Fintype.card_fin, Finset.prod_apply]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [← Fin.prod_univ_eq_prod_range (fun j => A j ω (σ (Fin.ofNat n j))) n]
  exact prod_congr rfl fun j _ => by simp

end AISafetyAtlas.Examples.Learning.BudgetLevels

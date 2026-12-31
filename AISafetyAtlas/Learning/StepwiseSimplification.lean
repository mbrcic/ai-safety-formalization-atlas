module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Simplify a long computation step by step

A long computation has a state that grows at each step. To keep it small, simplify it after each step, and go on with the simplified state. How far
off is the end result? Here the steps are linear and random, with known laws. A simplification projects the state on `m` directions, those that
matter most for the steps still to come.

* `exists_keep` -- one simplification.
* `meanError_eq` -- **with symmetry the errors of the steps do not mix:** the mean error is exactly the sum of what each simplification costs.
* `sum_loss_le` -- **the costs of all steps share one budget,** as what is removed once cannot be removed again.
* `exists_simplification_of_symmetry` -- so the mean error is at most `1 / (m + 1)` of the scale, for any number of steps.
* `exists_simplification` -- without any symmetry, and with orthogonal projections chosen from the later steps alone, it is at most `k / (m + 1)` of the scale, for `k`
  steps.
* `exists_simplification_of_moment` -- **the factor `k` is not needed, with or without symmetry.** The projections are then in general not orthogonal: each fits the second
  moments of the state that it simplifies (`exists_split`), so that what it drops is uncorrelated with what it keeps. Then the errors of the steps do not mix
  (`meanError_eq_of_moment`).
* `exists_product_estimate`, `exists_product_estimate_of_shift` -- both for the mean over all inputs of a product of random functions. Many
  estimates have this form: the chance that all output neurons are active, or the share of inputs that meet all rules.
* `exists_product_estimate_of_moment`, `exists_product_estimate_of_bounds` -- the same with no factor `k`, and with a bound for each input.
* `exists_product_estimate_le_sampling` -- **for every product of independent random functions on a finite set, `m + 1` times the mean squared error is at most the mean of
  the squared product.**
* `exists_inputs`, `exists_product_estimate_of_inputs` -- **`m` well chosen fixed inputs do about as well:** `1 / m` in place of `1 / (m + 1)`, less the part that comes from the answer, with no
  independence and on any probability space. They are a case of the projections here. So for products the number of directions alone does not show that a method beats sampling. A bound on the
  errors of all budgets added up does (`AISafetyAtlas.Learning.ErrorOverAllBudgets` with symmetry, `AISafetyAtlas.Learning.BudgetLevels` without), as `1 / m` adds up to infinity.

The scale is the product of bounds, one for the mean square of each factor. With shifts and exact bounds it is the mean of the squared product, and sampling `m`
inputs has a mean squared error of `1 / m` times this, less the part that comes from the answer itself. Without symmetry this scale can be much larger than the mean of the
squared product; `exists_product_estimate_le_sampling` has the mean of the squared product in its place. So this estimator, which draws no inputs, needs about as many directions
as sampling needs inputs. If the answer itself makes up most of the squared product, sampling can need far fewer.

## Scope

* The steps are independent, and their laws are known. The error is a mean over the draw of the steps: nothing is said about one given computation.
  A trained network is not covered.
* The states are vectors of finite length. Nonlinear steps are covered only as functions that are multiplied together.
* The projections are shown to exist, from the laws alone. **How much work it takes to find and to use them is not treated.** A state is a vector with an
  entry for each input, and the theorems count the directions kept, not the time.
* `m` directions are kept at each step.
* The projections of `exists_simplification` depend on the laws of the later steps only. Those of `exists_simplification_of_moment` depend also on the start and on the laws
  of the earlier steps. Whether orthogonal projections can do without a factor that grows with `k` is left open.

## Provenance

This is the deduction-projection estimator of the Alignment Research Center. Theorem 20 of W. Wu's note "Products of symmetric random functions" (2026) is
the case with symmetry, for compact Gelfand pairs and factors with one common law. J. Hilton's note "Deductive estimation for random halfspace intersections"
(2025) has the sketch of the single simplification, and for halfspaces a bound with `k ^ 2` in place of `k` that does not use symmetry. The proofs follow
these notes. Here the spaces are finite (for any probability space with symmetry see `AISafetyAtlas.Learning.SymmetricProducts`), the factors may have different laws, and the steps may be any linear maps; the symmetry enters only as a
commutative algebra of forms. Hilton's section 7 and Wu's section 2.3 already have that the steps share one
budget, which gives the factor `k` here (`sum_loss_le`).

The notes get uncorrelated errors from symmetry. The part without symmetry (`exists_split` and what follows from it) is not in them; its proof was found for the atlas. The idea to
weigh what is dropped by the past and by the future at once is that of balanced truncation in control theory.
-/

namespace AISafetyAtlas.Learning.StepwiseSimplification

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- The exact state after `n` steps: step `i` multiplies by the matrix `a i`, and the start is `v`. -/
@[expose] public noncomputable def run (a : ℕ → ι → ι → ℝ) (v : ι → ℝ) : ℕ → ι → ℝ
  | 0 => v
  | n + 1 => of (a n) *ᵥ run a v n

/-- The simplified state: after step `i` it is replaced by its image under `P i`. -/
@[expose] public noncomputable def simplified (a : ℕ → ι → ι → ℝ) (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) : ℕ → ι → ℝ
  | 0 => v
  | n + 1 => P n *ᵥ (of (a n) *ᵥ simplified a P v n)

/-- The mean of `Aᵀ M A`: how much a form `M` after a random step weighs a vector before it. -/
@[expose] public noncomputable def pull (μ : Measure Ω) (A : Ω → ι → ι → ℝ) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  of fun s t => ∫ ω, ((of (A ω))ᵀ * M * of (A ω)) s t ∂μ

/-- How much the random steps from `i` on make of a vector, measured by `Q` after step `k`. It depends on the law of the steps only. -/
@[expose] public noncomputable def weight (μ : Measure Ω) (A : ℕ → Ω → ι → ι → ℝ) (Q : Matrix ι ι ℝ) (k : ℕ) (i : ℕ) : Matrix ι ι ℝ :=
  if i < k then pull μ (A i) (weight μ A Q k (i + 1)) else Q
termination_by k - i

/-- Independent random steps with finite second moments. On average a step makes no vector longer than by the factor `b i` (in squares), and
neither does its transpose. -/
public structure RandomSteps (μ : Measure Ω) (A : ℕ → Ω → ι → ι → ℝ) (b : ℕ → ℝ) : Prop where
  measurable : ∀ i, Measurable (A i)
  memLp : ∀ i s t, MemLp (fun ω => A i ω s t) 2 μ
  indep : iIndepFun A μ
  nonneg : ∀ i, 0 ≤ b i
  col_le : ∀ i x, ∫ ω, (of (A i ω) *ᵥ x) ⬝ᵥ (of (A i ω) *ᵥ x) ∂μ ≤ b i * (x ⬝ᵥ x)
  row_le : ∀ i x, ∫ ω, (x ᵥ* of (A i ω)) ⬝ᵥ (x ᵥ* of (A i ω)) ∂μ ≤ b i * (x ⬝ᵥ x)

variable [IsProbabilityMeasure μ] {A : ℕ → Ω → ι → ι → ℝ} {b : ℕ → ℝ}

private theorem integrable_pull {A : Ω → ι → ι → ℝ} (hA : ∀ s t, MemLp (fun ω => A ω s t) 2 μ) (M : Matrix ι ι ℝ) (s t : ι) :
    Integrable (fun ω => ((of (A ω))ᵀ * M * of (A ω)) s t) μ := by
  simp only [mul_apply, transpose_apply, of_apply, sum_mul]
  refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => ?_
  have := ((hA l s).integrable_mul (hA j t)).mul_const (M l j)
  refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply]; ring

private theorem form_eq (a : ι → ι → ℝ) (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    (of a *ᵥ x) ⬝ᵥ (M *ᵥ (of a *ᵥ y)) = ∑ s, ∑ t, ((of a)ᵀ * M * of a) s t * (x s * y t) := by
  have : (of a *ᵥ x) ⬝ᵥ (M *ᵥ (of a *ᵥ y)) = x ⬝ᵥ (((of a)ᵀ * M * of a) *ᵥ y) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  rw [this]
  simp only [dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

/-- The mean of a form after one independent random step. -/
private theorem integral_form {A : Ω → ι → ι → ℝ} (hA : ∀ s t, MemLp (fun ω => A ω s t) 2 μ) {x y : Ω → ι → ℝ}
    (hx : ∀ s, MemLp (fun ω => x ω s) 2 μ) (hy : ∀ s, MemLp (fun ω => y ω s) 2 μ)
    (h : IndepFun A (fun ω => (x ω, y ω)) μ) (M : Matrix ι ι ℝ) :
    Integrable (fun ω => (of (A ω) *ᵥ x ω) ⬝ᵥ (M *ᵥ (of (A ω) *ᵥ y ω))) μ ∧
    ∫ ω, (of (A ω) *ᵥ x ω) ⬝ᵥ (M *ᵥ (of (A ω) *ᵥ y ω)) ∂μ = ∫ ω, x ω ⬝ᵥ (pull μ A M *ᵥ y ω) ∂μ := by
  have ind (s t : ι) : IndepFun (fun ω => ((of (A ω))ᵀ * M * of (A ω)) s t) (fun ω => x ω s * y ω t) μ := by
    refine h.comp (φ := fun a : ι → ι → ℝ => ((of a)ᵀ * M * of a) s t) (ψ := fun p : (ι → ℝ) × (ι → ℝ) => p.1 s * p.2 t) ?_ ?_
    · simp only [mul_apply, transpose_apply, of_apply]; fun_prop
    · fun_prop
  have int (s t : ι) : Integrable (fun ω => ((of (A ω))ᵀ * M * of (A ω)) s t * (x ω s * y ω t)) μ :=
    (ind s t).integrable_mul (integrable_pull hA M s t) ((hx s).integrable_mul (hy t))
  have int' (s t : ι) : Integrable (fun ω => x ω s * (pull μ A M s t * y ω t)) μ :=
    (((hx s).integrable_mul (hy t)).const_mul (pull μ A M s t)).congr (Filter.Eventually.of_forall fun ω => by
      simp only [Pi.mul_apply]; ring)
  simp only [form_eq]
  refine ⟨integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => int s t, ?_⟩
  simp only [dotProduct, mulVec, mul_sum]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => int s t,
    integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => int' s t]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun t _ => int s t, integral_finsetSum _ fun t _ => int' s t]
  refine sum_congr rfl fun t _ => ?_
  rw [(ind s t).integral_fun_mul_eq_mul_integral (integrable_pull hA M s t).1 ((hx s).integrable_mul (hy t)).1]
  rw [show (fun ω => x ω s * (pull μ A M s t * y ω t)) = fun ω => pull μ A M s t * (x ω s * y ω t) from funext fun ω => by ring,
    integral_const_mul]
  rfl

private theorem memLp_step {A : Ω → ι → ι → ℝ} (hA : ∀ s t, MemLp (fun ω => A ω s t) 2 μ) {x : Ω → ι → ℝ}
    (hx : ∀ s, MemLp (fun ω => x ω s) 2 μ) (h : IndepFun A x μ) (s : ι) : MemLp (fun ω => (of (A ω) *ᵥ x ω) s) 2 μ := by
  simp only [mulVec, dotProduct, of_apply]
  refine memLp_finsetSum _ fun t _ => ?_
  have ind : IndepFun (fun ω => A ω s t ^ 2) (fun ω => x ω t ^ 2) μ :=
    h.comp (φ := fun a : ι → ι → ℝ => a s t ^ 2) (ψ := fun p : ι → ℝ => p t ^ 2) (by fun_prop) (by fun_prop)
  refine (memLp_two_iff_integrable_sq (f := fun ω => A ω s t * x ω t) ((hA s t).1.mul (hx t).1)).2 ?_
  exact (ind.integrable_mul (hA s t).integrable_sq (hx t).integrable_sq).congr (Filter.Eventually.of_forall fun ω => by
    simp only [Pi.mul_apply]; ring)

private theorem memLp_mulVec (P : Matrix ι ι ℝ) {x : Ω → ι → ℝ} (hx : ∀ s, MemLp (fun ω => x ω s) 2 μ) (s : ι) :
    MemLp (fun ω => (P *ᵥ x ω) s) 2 μ := by
  simp only [mulVec, dotProduct]
  exact memLp_finsetSum _ fun t _ => (hx t).const_mul _

private theorem measurable_mulVec : Measurable fun p : (ι → ι → ℝ) × (ι → ℝ) => of p.1 *ᵥ p.2 := by
  refine measurable_pi_lambda _ fun s => ?_
  simp only [mulVec, dotProduct, of_apply]; fun_prop

/-- The state before step `n` is independent of step `n`. -/
private theorem indep_state {A : ℕ → Ω → ι → ι → ℝ} (hm : ∀ i, Measurable (A i)) (hi : iIndepFun A μ) (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) (n : ℕ) :
    IndepFun (A n) (fun ω => (run (fun i => A i ω) v n, simplified (fun i => A i ω) P v n)) μ := by
  have key : ∀ n, ∃ φ : ((i : Finset.range n) → ι → ι → ℝ) → (ι → ℝ) × (ι → ℝ), Measurable φ ∧
      ∀ a : ℕ → ι → ι → ℝ, (run a v n, simplified a P v n) = φ fun i => a i := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => (v, v), measurable_const, fun a => rfl⟩
    | succ n ih =>
      obtain ⟨φ, hφ, e⟩ := ih
      have r : Measurable fun z : ((i : Finset.range (n + 1)) → ι → ι → ℝ) =>
          φ fun i : Finset.range n => z ⟨i, Finset.mem_range.2 ((Finset.mem_range.1 i.2).trans n.lt_succ_self)⟩ := by fun_prop
      have l : Measurable fun z : ((i : Finset.range (n + 1)) → ι → ι → ℝ) => z ⟨n, Finset.mem_range.2 n.lt_succ_self⟩ :=
        measurable_pi_apply _
      have c : Measurable fun x : ι → ℝ => P n *ᵥ x := measurable_mulVec.comp (measurable_const.prodMk measurable_id)
      refine ⟨_, (measurable_mulVec.comp (l.prodMk r.fst)).prodMk (c.comp (measurable_mulVec.comp (l.prodMk r.snd))), fun a => ?_⟩
      have := e a
      simp only [Function.comp, ← this]; rfl
  obtain ⟨φ, hφ, e⟩ := key n
  have pr : Measurable fun z : (({n} : Finset ℕ) → ι → ι → ℝ) => z ⟨n, Finset.mem_singleton_self n⟩ := by fun_prop
  have h := (hi.indepFun_finset {n} (Finset.range n) (by simp) hm).comp pr hφ
  have e2 : (fun ω => (run (fun i => A i ω) v n, simplified (fun i => A i ω) P v n)) = φ ∘ fun ω (i : Finset.range n) => A i ω :=
    funext fun ω => e fun i => A i ω
  rw [e2]; exact h

/-- **One simplification.** For each form `M` some projection of rank at most `m`, a polynomial in `M`, loses at most `trace M / (m + 1)` for each unit of
squared length that it removes. -/
public theorem exists_keep {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (m : ℕ) : ∃ p : Polynomial ℝ,
    (Polynomial.aeval M p)ᵀ = Polynomial.aeval M p ∧ Polynomial.aeval M p * Polynomial.aeval M p = Polynomial.aeval M p ∧ (Polynomial.aeval M p).rank ≤ m ∧
    ∀ x : ι → ℝ, ((1 - Polynomial.aeval M p) *ᵥ x) ⬝ᵥ (M *ᵥ ((1 - Polynomial.aeval M p) *ᵥ x)) ≤
      M.trace / (m + 1) * (((1 - Polynomial.aeval M p) *ᵥ x) ⬝ᵥ ((1 - Polynomial.aeval M p) *ᵥ x)) := by
  classical
  let e := hM.1.eigenvalues
  have e0 (i) : 0 ≤ e i := hM.eigenvalues_nonneg i
  have tr : M.trace = ∑ i, e i := by simpa using hM.1.trace_eq_sum_eigenvalues
  let S : Finset ℝ := univ.image e
  let p : Polynomial ℝ := Lagrange.interpolate S id fun r => if M.trace < (m + 1) * r then 1 else 0
  have pe (i) : p.eval (e i) = if M.trace < (m + 1) * e i then 1 else 0 :=
    Lagrange.eval_interpolate_at_node (s := S) (v := id) _ (Set.injOn_id _) (mem_image_of_mem e (mem_univ i))
  let φ := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hM.1.eigenvectorUnitary
  have hφ : M = φ (diagonal e) := by simpa [φ, e, Function.comp_def] using hM.1.spectral_theorem
  let f : ι → ℝ := fun i => if M.trace < (m + 1) * e i then 1 else 0
  have dp : Polynomial.aeval (diagonal e) p = diagonal f := by
    have := (Polynomial.aeval_algHom_apply (diagonalAlgHom ℝ (n := ι) (α := ℝ)) e p)
    have h2 : Polynomial.aeval e p = f := by
      funext i
      have := (Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : ι => ℝ) i) e p).symm
      simp only [Pi.evalAlgHom_apply] at this
      rw [this, Polynomial.coe_aeval_eq_eval]; exact pe i
    rw [h2] at this; simpa using this
  have hp : Polynomial.aeval M p = φ (diagonal f) := by
    rw [← dp]; conv_lhs => rw [hφ]
    exact Polynomial.aeval_algHom_apply (φ : Matrix ι ι ℝ →ₐ[ℝ] Matrix ι ι ℝ) (diagonal e) p
  have ff (i) : f i * f i = f i := by simp only [f]; split_ifs <;> simp
  have hU (d : ι → ℝ) : φ (diagonal d) = (hM.1.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal d * (hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ := by
    simp [φ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  have hT (d : ι → ℝ) : (φ (diagonal d))ᵀ = φ (diagonal d) := by
    rw [hU]; simp [conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc]
  have card : (univ.filter fun i => M.trace < (m + 1) * e i).card ≤ m := by
    by_contra h
    push Not at h
    have ne : (univ.filter fun i => M.trace < (m + 1) * e i).Nonempty := card_pos.1 (by omega)
    have h1 := sum_lt_sum_of_nonempty ne fun i hi => (mem_filter.1 hi).2
    rw [sum_const, nsmul_eq_mul, ← mul_sum] at h1
    have h2 : ∑ i ∈ univ.filter (fun i => M.trace < (m + 1) * e i), e i ≤ M.trace := by
      rw [tr]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => e0 i
    have h3 : (m + 1 : ℝ) ≤ (univ.filter fun i => M.trace < (m + 1) * e i).card := by exact_mod_cast h
    have t0 : 0 ≤ M.trace := by rw [tr]; exact sum_nonneg fun i _ => e0 i
    have : (0:ℝ) < m + 1 := by positivity
    nlinarith
  refine ⟨p, by rw [hp, hT], by rw [hp, ← map_mul, diagonal_mul_diagonal]; simp only [ff], ?_, fun x => ?_⟩
  · rw [hp, hU]
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    rw [rank_diagonal, Fintype.card_subtype]
    refine (card_le_card fun i hi => ?_).trans card
    simp only [mem_filter, mem_univ, true_and, f] at hi ⊢
    by_contra h; simp [h] at hi
  · set c := M.trace / (m + 1) with hc
    have mp : (0:ℝ) < m + 1 := by positivity
    have psd : (φ (diagonal fun i => (1 - f i) * (c - e i) * (1 - f i))).PosSemidef := by
      rw [hU]
      refine PosSemidef.mul_mul_conjTranspose_same (PosSemidef.diagonal fun i => ?_) _
      simp only [f, Pi.zero_apply]
      split_ifs with h
      · simp
      · have : e i ≤ c := by rw [hc, le_div_iff₀ mp]; linarith
        simp; exact this
    have eq : φ (diagonal fun i => (1 - f i) * (c - e i) * (1 - f i)) = (1 - Polynomial.aeval M p)ᵀ * (c • (1 : Matrix ι ι ℝ) - M) * (1 - Polynomial.aeval M p) := by
      have h1 : 1 - Polynomial.aeval M p = φ (diagonal fun i => 1 - f i) := by
        rw [hp, ← map_one φ, ← map_sub, ← diagonal_one, diagonal_sub]
      have h2 : c • (1 : Matrix ι ι ℝ) - M = φ (diagonal fun i => c - e i) := by
        conv_lhs => rw [hφ, ← map_one φ, ← map_smul, ← map_sub, ← diagonal_one, ← diagonal_smul, diagonal_sub]
        simp
      rw [h1, h2, hT, ← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
    have := psd.dotProduct_mulVec_nonneg x
    rw [eq, star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
    generalize (1 - Polynomial.aeval M p) *ᵥ x = z at this ⊢
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at this
    linarith

/-- What the simplification after step `i` costs, measured by `M`. -/
@[expose] public noncomputable def loss (μ : Measure Ω) (A : ℕ → Ω → ι → ι → ℝ) (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) (M : Matrix ι ι ℝ) (i : ℕ) : ℝ :=
  ∫ ω, ((1 - P i) *ᵥ (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i)) ⬝ᵥ
    (M *ᵥ ((1 - P i) *ᵥ (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i))) ∂μ

private theorem weight_of_lt {Q : Matrix ι ι ℝ} {k i : ℕ} (h : i < k) : weight μ A Q k i = pull μ (A i) (weight μ A Q k (i + 1)) := by
  rw [weight, if_pos h]
private theorem weight_self (Q : Matrix ι ι ℝ) (k : ℕ) : weight μ A Q k k = Q := by rw [weight, if_neg (lt_irrefl k)]

private theorem memLp_states (h : RandomSteps μ A b) (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) (n : ℕ) :
    (∀ s, MemLp (fun ω => run (fun i => A i ω) v n s) 2 μ) ∧ ∀ s, MemLp (fun ω => simplified (fun i => A i ω) P v n s) 2 μ := by
  induction n with
  | zero => exact ⟨fun s => memLp_const _, fun s => memLp_const _⟩
  | succ n ih =>
    have i := indep_state h.measurable h.indep P v n
    exact ⟨memLp_step (h.memLp n) ih.1 (i.comp measurable_id measurable_fst),
      memLp_mulVec _ (memLp_step (h.memLp n) ih.2 (i.comp measurable_id measurable_snd))⟩

private theorem indep_sub (h : RandomSteps μ A b) (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) (n : ℕ) :
    IndepFun (A n) (fun ω => (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n, simplified (fun i => A i ω) P v n)) μ :=
  (indep_state h.measurable h.indep P v n).comp measurable_id ((measurable_fst.sub measurable_snd).prodMk measurable_snd)

private theorem error_succ (a : ℕ → ι → ι → ℝ) (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) (n : ℕ) :
    run a v (n + 1) - simplified a P v (n + 1) = of (a n) *ᵥ (run a v n - simplified a P v n) + (1 - P n) *ᵥ (of (a n) *ᵥ simplified a P v n) := by
  simp only [run, simplified, mulVec_sub, sub_mulVec, one_mulVec]; abel

private theorem integrable_form {x y : Ω → ι → ℝ} (hx : ∀ s, MemLp (fun ω => x ω s) 2 μ) (hy : ∀ s, MemLp (fun ω => y ω s) 2 μ) (M : Matrix ι ι ℝ) :
    Integrable (fun ω => x ω ⬝ᵥ (M *ᵥ y ω)) μ := by
  simp only [dotProduct]
  exact integrable_finsetSum _ fun s _ => (hx s).integrable_mul (memLp_mulVec M hy s)

private theorem symm_form {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (x y : ι → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

private theorem pull_posSemidef {A : Ω → ι → ι → ℝ} (hA : ∀ s t, MemLp (fun ω => A ω s t) 2 μ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    (pull μ A M).PosSemidef := by
  have hs : Mᵀ = M := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.1
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext s t
    simp only [conjTranspose_apply, star_trivial, pull, of_apply]
    congr 1; funext ω
    rw [← transpose_apply ((of (A ω))ᵀ * M * of (A ω)), transpose_mul, transpose_mul, transpose_transpose, hs, Matrix.mul_assoc]
  · have := (integral_form hA (x := fun _ => x) (y := fun _ => x) (fun s => memLp_const _) (fun s => memLp_const _)
      (indepFun_const_right _ _) M).2
    rw [integral_const, probReal_univ, one_smul] at this
    rw [star_trivial, ← this]
    exact integral_nonneg fun ω => by simpa using hM.dotProduct_mulVec_nonneg (of (A ω) *ᵥ x)

private theorem weight_posSemidef (h : RandomSteps μ A b) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (k : ℕ) (i : ℕ) : (weight μ A Q k i).PosSemidef := by
  induction hd : k - i generalizing i with
  | zero => rw [weight, if_neg (by omega)]; exact hQ
  | succ d ih => rw [weight_of_lt (by omega)]; exact pull_posSemidef (h.memLp i) (ih (i + 1) (by omega))

private theorem trace_pull_le (h : RandomSteps μ A b) (i : ℕ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : (pull μ (A i) M).trace ≤ b i * M.trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hM.nonneg
  rw [star_eq_conjTranspose] at hB
  subst hB
  have e (a : ι → ι → ℝ) : ((of a)ᵀ * (Bᴴ * B) * of a).trace = ∑ j, (B j ᵥ* of a) ⬝ᵥ (B j ᵥ* of a) := by
    rw [show (of a)ᵀ * (Bᴴ * B) * of a = (B * of a)ᵀ * (B * of a) by
      rw [transpose_mul, conjTranspose_eq_transpose_of_trivial]; simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [trace, Matrix.diag, mul_apply, transpose_apply, dotProduct, vecMul]
  have e' : (Bᴴ * B).trace = ∑ j, B j ⬝ᵥ B j := by
    rw [trace_mul_comm]; simp [trace, Matrix.diag, mul_apply, dotProduct]
  have int (j) : Integrable (fun ω => (B j ᵥ* of (A i ω)) ⬝ᵥ (B j ᵥ* of (A i ω))) μ := by
    simp only [dotProduct]
    have m (t) : MemLp (fun ω => (B j ᵥ* of (A i ω)) t) 2 μ := by
      simp only [vecMul, dotProduct, of_apply]
      exact memLp_finsetSum _ fun s _ => (h.memLp i s t).const_mul _
    exact integrable_finsetSum _ fun t _ => (m t).integrable_mul (m t)
  calc (pull μ (A i) (Bᴴ * B)).trace = ∫ ω, ((of (A i ω))ᵀ * (Bᴴ * B) * of (A i ω)).trace ∂μ := by
        simp only [trace, Matrix.diag, pull, of_apply]
        rw [integral_finsetSum _ fun s _ => integrable_pull (h.memLp i) (Bᴴ * B) s s]
    _ = ∑ j, ∫ ω, (B j ᵥ* of (A i ω)) ⬝ᵥ (B j ᵥ* of (A i ω)) ∂μ := by
        simp only [e]; exact integral_finsetSum _ fun j _ => int j
    _ ≤ ∑ j, b i * (B j ⬝ᵥ B j) := sum_le_sum fun j _ => h.row_le i (B j)
    _ = _ := by rw [e', mul_sum]

private theorem trace_weight_le (h : RandomSteps μ A b) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (k : ℕ) (i : ℕ) :
    (weight μ A Q k i).trace ≤ (∏ j ∈ Ico i k, b j) * Q.trace := by
  induction hd : k - i generalizing i with
  | zero => rw [weight, if_neg (by omega), Ico_eq_empty (by omega)]; simp
  | succ d ih =>
    rw [weight_of_lt (by omega), prod_eq_prod_Ico_succ_bot (by omega), mul_assoc]
    exact (trace_pull_le h i (weight_posSemidef h hQ k (i + 1))).trans (mul_le_mul_of_nonneg_left (ih (i + 1) (by omega)) (h.nonneg i))

/-- The mean error after `n` steps, measured by `M`. -/
@[expose] public noncomputable def meanError (μ : Measure Ω) (A : ℕ → Ω → ι → ι → ℝ) (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) (M : Matrix ι ι ℝ) (n : ℕ) : ℝ :=
  ∫ ω, (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n) ⬝ᵥ
    (M *ᵥ (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n)) ∂μ

private noncomputable def size (μ : Measure Ω) (A : ℕ → Ω → ι → ι → ℝ) (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, simplified (fun i => A i ω) P v n ⬝ᵥ simplified (fun i => A i ω) P v n ∂μ

private theorem meanError_zero (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) (M : Matrix ι ι ℝ) : meanError μ A P v M 0 = 0 := by
  simp [meanError, run, simplified]

private theorem form_add_symm {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (u z : ι → ℝ) :
    (u + z) ⬝ᵥ (M *ᵥ (u + z)) = u ⬝ᵥ (M *ᵥ u) + 2 * (u ⬝ᵥ (M *ᵥ z)) + z ⬝ᵥ (M *ᵥ z) := by
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, symm_form hM z u]; ring

private theorem integral_three {f g l : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hl : Integrable l μ) :
    ∫ ω, (f ω + 2 * g ω + l ω) ∂μ = ∫ ω, f ω ∂μ + 2 * ∫ ω, g ω ∂μ + ∫ ω, l ω ∂μ := by
  rw [integral_add (f := fun ω => f ω + 2 * g ω) (hf.add (hg.const_mul 2)) hl, integral_add hf (hg.const_mul 2), integral_const_mul]

/-- **With symmetry the errors of the steps do not mix.** Let the means over each step keep a commutative algebra of forms, which holds `Q` and all
projections. Then the mean error is exactly the sum of what the single simplifications cost. -/
public theorem meanError_eq (h : RandomSteps μ A b) (𝒟 : Subalgebra ℝ (Matrix ι ι ℝ)) (comm : ∀ M ∈ 𝒟, ∀ N ∈ 𝒟, M * N = N * M)
    (hpull : ∀ i, ∀ M ∈ 𝒟, pull μ (A i) M ∈ 𝒟) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hQD : Q ∈ 𝒟) {k : ℕ} {P : ℕ → Matrix ι ι ℝ}
    (hPD : ∀ i, P i ∈ 𝒟) (hT : ∀ i, (P i)ᵀ = P i) (hP : ∀ i, P i * P i = P i) (v : ι → ℝ) :
    meanError μ A P v Q k = ∑ i ∈ range k, loss μ A P v (weight μ A Q k (i + 1)) i := by
  have wD (i) : weight μ A Q k i ∈ 𝒟 := by
    induction hd : k - i generalizing i with
    | zero => rw [weight, if_neg (by omega)]; exact hQD
    | succ d ih => rw [weight_of_lt (by omega)]; exact hpull i _ (ih (i + 1) (by omega))
  have ws (i) : (weight μ A Q k i)ᵀ = weight μ A Q k i := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using (weight_posSemidef h hQ k i).1
  have mD (n : ℕ) (s) : MemLp (fun ω => (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n) s) 2 μ :=
    ((memLp_states h P v n).1 s).sub ((memLp_states h P v n).2 s)
  have mG (n : ℕ) := (memLp_states h P v n).2
  have iD (n : ℕ) : IndepFun (A n) (fun ω => run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n) μ :=
    (indep_sub h P v n).comp measurable_id measurable_fst
  have iG (n : ℕ) : IndepFun (A n) (fun ω => simplified (fun i => A i ω) P v n) μ := (indep_sub h P v n).comp measurable_id measurable_snd
  -- the error and the simplified state stay orthogonal for every form in the algebra
  have inv (n : ℕ) : ∀ N ∈ 𝒟, ∫ ω, (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n) ⬝ᵥ
      (N *ᵥ simplified (fun i => A i ω) P v n) ∂μ = 0 := by
    induction n with
    | zero => intro N _; simp [run, simplified]
    | succ n ih =>
      intro N hN
      have e (ω : Ω) : (run (fun i => A i ω) v (n + 1) - simplified (fun i => A i ω) P v (n + 1)) ⬝ᵥ (N *ᵥ simplified (fun i => A i ω) P v (n + 1))
          = (of (A n ω) *ᵥ (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n)) ⬝ᵥ
            ((N * P n) *ᵥ (of (A n ω) *ᵥ simplified (fun i => A i ω) P v n)) := by
        rw [error_succ, add_dotProduct]
        have z : ((1 - P n) *ᵥ (of (A n ω) *ᵥ simplified (fun i => A i ω) P v n)) ⬝ᵥ (N *ᵥ simplified (fun i => A i ω) P v (n + 1)) = 0 := by
          rw [simplified, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_sub, transpose_one, hT, mulVec_mulVec, mulVec_mulVec,
            show (1 - P n) * N * P n = 0 by
              rw [Matrix.mul_assoc, comm N hN _ (hPD n), ← Matrix.mul_assoc, sub_mul, one_mul, hP, sub_self, Matrix.zero_mul]]
          simp
        rw [z, add_zero, simplified, mulVec_mulVec]
      simp only [e]
      rw [(integral_form (h.memLp n) (mD n) (mG n) (indep_sub h P v n) (N * P n)).2]
      exact ih _ (hpull n _ (mul_mem hN (hPD n)))
  have step (n : ℕ) (hn : n < k) : meanError μ A P v (weight μ A Q k (n + 1)) (n + 1) =
      meanError μ A P v (weight μ A Q k n) n + loss μ A P v (weight μ A Q k (n + 1)) n := by
    set M := weight μ A Q k (n + 1) with hM
    have a1 := integral_form (h.memLp n) (mD n) (mD n) ((iD n).comp measurable_id (measurable_id.prodMk measurable_id)) M
    have a2 := integral_form (h.memLp n) (mD n) (mG n) (indep_sub h P v n) (M * (1 - P n))
    have mz := memLp_mulVec (1 - P n) (memLp_step (h.memLp n) (mG n) (iG n))
    have a3 := integrable_form mz mz M
    have hs : Mᵀ = M := ws (n + 1)
    simp only [meanError, error_succ, form_add_symm hs]
    have r (ω : Ω) : (of (A n ω) *ᵥ (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n)) ⬝ᵥ
        (M *ᵥ ((1 - P n) *ᵥ (of (A n ω) *ᵥ simplified (fun i => A i ω) P v n))) =
        (of (A n ω) *ᵥ (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n)) ⬝ᵥ
        ((M * (1 - P n)) *ᵥ (of (A n ω) *ᵥ simplified (fun i => A i ω) P v n)) := by rw [mulVec_mulVec _ M]
    simp only [r]
    rw [integral_three a1.1 a2.1 a3, a1.2, a2.2, inv n _ (hpull n _ (mul_mem (wD _) (sub_mem (one_mem _) (hPD n)))), weight_of_lt hn]
    simp [loss, hM]
  have main (n : ℕ) (hn : n ≤ k) : meanError μ A P v (weight μ A Q k n) n = ∑ i ∈ range n, loss μ A P v (weight μ A Q k (i + 1)) i := by
    induction n with
    | zero => simp [meanError_zero]
    | succ n ih => rw [step n (by omega), ih (by omega), sum_range_succ]
  simpa [weight_self] using main k le_rfl

/-- Without symmetry the mean error is at most `k` times that sum. -/
public theorem meanError_le_mul (h : RandomSteps μ A b) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (k : ℕ) (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) :
    meanError μ A P v Q k ≤ k * ∑ i ∈ range k, loss μ A P v (weight μ A Q k (i + 1)) i := by
  have mD (n : ℕ) (s) : MemLp (fun ω => (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n) s) 2 μ :=
    ((memLp_states h P v n).1 s).sub ((memLp_states h P v n).2 s)
  have mG (n : ℕ) := (memLp_states h P v n).2
  have iD (n : ℕ) : IndepFun (A n) (fun ω => run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n) μ :=
    (indep_sub h P v n).comp measurable_id measurable_fst
  have iG (n : ℕ) : IndepFun (A n) (fun ω => simplified (fun i => A i ω) P v n) μ := (indep_sub h P v n).comp measurable_id measurable_snd
  have main (n : ℕ) (hn : n ≤ k) : meanError μ A P v (weight μ A Q k n) n ≤ n * ∑ i ∈ range n, loss μ A P v (weight μ A Q k (i + 1)) i := by
    induction n with
    | zero => simp [meanError_zero]
    | succ n ih =>
      have ih := ih (by omega)
      set M := weight μ A Q k (n + 1) with hM
      have psd : M.PosSemidef := weight_posSemidef h hQ k (n + 1)
      have hs : Mᵀ = M := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using psd.1
      have a1 := integral_form (h.memLp n) (mD n) (mD n) ((iD n).comp measurable_id (measurable_id.prodMk measurable_id)) M
      have mz := memLp_mulVec (1 - P n) (memLp_step (h.memLp n) (mG n) (iG n))
      have a3 := integrable_form mz mz M
      have a4 := integrable_form (mD (n + 1)) (mD (n + 1)) M
      rcases Nat.eq_zero_or_pos n with rfl | n0
      · refine le_of_eq ?_
        have z (ω : Ω) : run (fun i => A i ω) v 0 - simplified (fun i => A i ω) P v 0 = 0 := sub_self v
        simp only [meanError, loss, error_succ, z, mulVec_zero, zero_add, range_one, sum_singleton, Nat.cast_one, one_mul, ← hM]
      have pt (u z : ι → ℝ) : (n : ℝ) * ((u + z) ⬝ᵥ (M *ᵥ (u + z))) ≤ (n + 1) * (u ⬝ᵥ (M *ᵥ u)) + n * (n + 1) * (z ⬝ᵥ (M *ᵥ z)) := by
        have p := psd.dotProduct_mulVec_nonneg (u + (-(n : ℝ)) • z)
        rw [star_trivial, form_add_symm hs, mulVec_smul, dotProduct_smul, dotProduct_smul, smul_dotProduct] at p
        rw [form_add_symm hs]
        simp only [smul_eq_mul] at p
        nlinarith
      have key : (n : ℝ) * meanError μ A P v M (n + 1) ≤ (n + 1) * meanError μ A P v (weight μ A Q k n) n + n * (n + 1) * loss μ A P v M n := by
        rw [weight_of_lt (show n < k by omega), ← hM]
        simp only [meanError, loss]
        rw [← a1.2, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add (a1.1.const_mul _) (a3.const_mul _)]
        refine integral_mono (a4.const_mul _) ((a1.1.const_mul _).add (a3.const_mul _)) fun ω => ?_
        simp only [error_succ]
        exact pt _ _
      rw [sum_range_succ, ← hM]
      push_cast
      have np : (0 : ℝ) < n := by exact_mod_cast n0
      have := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ n + 1 by positivity)
      refine le_of_mul_le_mul_left (key.trans ?_) np
      nlinarith
  simpa [weight_self] using main k le_rfl

private theorem size_succ_le (h : RandomSteps μ A b) (P : ℕ → Matrix ι ι ℝ) (hT : ∀ i, (P i)ᵀ = P i) (hP : ∀ i, P i * P i = P i) (v : ι → ℝ) (i : ℕ)
    {M : Matrix ι ι ℝ} {c : ℝ} (hM : ∀ x : ι → ℝ, ((1 - P i) *ᵥ x) ⬝ᵥ (M *ᵥ ((1 - P i) *ᵥ x)) ≤ c * (((1 - P i) *ᵥ x) ⬝ᵥ ((1 - P i) *ᵥ x))) (c0 : 0 ≤ c) :
    loss μ A P v M i ≤ c * (b i * size μ A P v i - size μ A P v (i + 1)) ∧ size μ A P v (i + 1) ≤ b i * size μ A P v i := by
  have mG (n : ℕ) := (memLp_states h P v n).2
  have iG : IndepFun (A i) (fun ω => simplified (fun i => A i ω) P v i) μ := (indep_sub h P v i).comp measurable_id measurable_snd
  have mw := memLp_step (h.memLp i) (mG i) iG
  have mz := memLp_mulVec (1 - P i) mw
  have a := integral_form (h.memLp i) (mG i) (mG i) (iG.comp measurable_id (measurable_id.prodMk measurable_id)) 1
  simp only [one_mulVec] at a
  have bd : ∫ ω, (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i) ⬝ᵥ (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i) ∂μ ≤ b i * size μ A P v i := by
    rw [a.2, size, ← integral_const_mul]
    have g1 := integrable_form (mG i) (mG i) (1 : Matrix ι ι ℝ)
    simp only [one_mulVec] at g1
    refine integral_mono (integrable_form (mG i) (mG i) _) (g1.const_mul _) fun ω => ?_
    have := (integral_form (h.memLp i) (x := fun _ => simplified (fun i => A i ω) P v i) (y := fun _ => simplified (fun i => A i ω) P v i)
      (fun s => memLp_const _) (fun s => memLp_const _) (indepFun_const_right _ _) 1).2
    simp only [one_mulVec] at this
    rw [integral_const, probReal_univ, one_smul] at this
    simp only
    rw [← this]; exact h.col_le i _
  have split (w : ι → ℝ) : ((1 - P i) *ᵥ w) ⬝ᵥ ((1 - P i) *ᵥ w) = w ⬝ᵥ w - (P i *ᵥ w) ⬝ᵥ (P i *ᵥ w) := by
    have e : (P i *ᵥ w) ⬝ᵥ (P i *ᵥ w) = w ⬝ᵥ (P i *ᵥ w) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hT, mulVec_mulVec, hP, dotProduct_comm]
    rw [sub_mulVec, one_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub, e, dotProduct_comm (P i *ᵥ w) w]; ring
  have g2 := integrable_form (mG (i + 1)) (mG (i + 1)) (1 : Matrix ι ι ℝ)
  simp only [one_mulVec] at g2
  have g3 := integrable_form mz mz (1 : Matrix ι ι ℝ)
  simp only [one_mulVec] at g3
  have e : ∫ ω, ((1 - P i) *ᵥ (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i)) ⬝ᵥ ((1 - P i) *ᵥ (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i)) ∂μ
      = ∫ ω, (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i) ⬝ᵥ (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i) ∂μ - size μ A P v (i + 1) := by
    rw [size, ← integral_sub a.1 g2]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω => split _)
  have nn : 0 ≤ ∫ ω, ((1 - P i) *ᵥ (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i)) ⬝ᵥ ((1 - P i) *ᵥ (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i)) ∂μ :=
    integral_nonneg fun ω => sum_nonneg fun s _ => mul_self_nonneg _
  refine ⟨?_, by linarith⟩
  calc loss μ A P v M i ≤ ∫ ω, c * (((1 - P i) *ᵥ (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i)) ⬝ᵥ ((1 - P i) *ᵥ (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i))) ∂μ :=
        integral_mono (integrable_form mz mz M) (g3.const_mul c) fun ω => hM _
    _ ≤ _ := by rw [integral_const_mul, e]; exact mul_le_mul_of_nonneg_left (by linarith) c0

/-- **The costs of all steps share one budget.** What one simplification removes is not there to be removed later, so the sum does not grow with `k`. -/
public theorem sum_loss_le (h : RandomSteps μ A b) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (k m : ℕ) (P : ℕ → Matrix ι ι ℝ) (hT : ∀ i, (P i)ᵀ = P i)
    (hP : ∀ i, P i * P i = P i) (v : ι → ℝ)
    (hk : ∀ i, ∀ x : ι → ℝ, ((1 - P i) *ᵥ x) ⬝ᵥ (weight μ A Q k (i + 1) *ᵥ ((1 - P i) *ᵥ x)) ≤
      (weight μ A Q k (i + 1)).trace / (m + 1) * (((1 - P i) *ᵥ x) ⬝ᵥ ((1 - P i) *ᵥ x))) :
    ∑ i ∈ range k, loss μ A P v (weight μ A Q k (i + 1)) i ≤ (∏ i ∈ range k, b i) * Q.trace * (v ⬝ᵥ v) / (m + 1) := by
  let R : ℕ → ℝ := fun i => (∏ j ∈ Ico i k, b j) * Q.trace * size μ A P v i / (m + 1)
  have mp : (0 : ℝ) < m + 1 := by positivity
  have st (i : ℕ) (hi : i ∈ range k) : loss μ A P v (weight μ A Q k (i + 1)) i ≤ R i - R (i + 1) := by
    have t0 := (weight_posSemidef h hQ k (i + 1)).trace_nonneg
    obtain ⟨l1, l2⟩ := size_succ_le h P hT hP v i (hk i) (div_nonneg t0 mp.le)
    refine l1.trans ?_
    have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (trace_weight_le h hQ k (i + 1)) mp.le) (sub_nonneg.2 l2)
    refine this.trans (le_of_eq ?_)
    simp only [R]
    rw [prod_eq_prod_Ico_succ_bot (mem_range.1 hi)]; ring
  refine (sum_le_sum st).trans ?_
  rw [sum_range_sub']
  have r0 : 0 ≤ R k := by
    refine div_nonneg (mul_nonneg (mul_nonneg (prod_nonneg fun j _ => h.nonneg j) hQ.trace_nonneg) ?_) mp.le
    exact integral_nonneg fun ω => sum_nonneg fun s _ => mul_self_nonneg _
  have : R 0 = (∏ i ∈ range k, b i) * Q.trace * (v ⬝ᵥ v) / (m + 1) := by simp [R, size, simplified]
  linarith

/-- **Simplify step by step.** For independent random steps there are projections of rank at most `m`, chosen from the law of the steps alone, for which
the mean error after `k` steps is at most `k / (m + 1)` times the scale. -/
public theorem exists_simplification (h : RandomSteps μ A b) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (k m : ℕ) (v : ι → ℝ) :
    ∃ P : ℕ → Matrix ι ι ℝ, (∀ i, (P i)ᵀ = P i ∧ P i * P i = P i ∧ (P i).rank ≤ m) ∧
      meanError μ A P v Q k ≤ k * ((∏ i ∈ range k, b i) * Q.trace * (v ⬝ᵥ v) / (m + 1)) := by
  choose p h1 h2 h3 h4 using fun i => exists_keep (weight_posSemidef h hQ k (i + 1)) m
  exact ⟨_, fun i => ⟨h1 i, h2 i, h3 i⟩, (meanError_le_mul h hQ k _ v).trans
    (mul_le_mul_of_nonneg_left (sum_loss_le h hQ k m _ h1 h2 v h4) k.cast_nonneg)⟩

/-- **With symmetry the number of steps does not matter:** then the mean error is at most `1 / (m + 1)` times the scale. -/
public theorem exists_simplification_of_symmetry (h : RandomSteps μ A b) (𝒟 : Subalgebra ℝ (Matrix ι ι ℝ)) (comm : ∀ M ∈ 𝒟, ∀ N ∈ 𝒟, M * N = N * M)
    (hpull : ∀ i, ∀ M ∈ 𝒟, pull μ (A i) M ∈ 𝒟) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hQD : Q ∈ 𝒟) (k m : ℕ) (v : ι → ℝ) :
    ∃ P : ℕ → Matrix ι ι ℝ, (∀ i, (P i)ᵀ = P i ∧ P i * P i = P i ∧ (P i).rank ≤ m ∧ P i ∈ 𝒟) ∧
      meanError μ A P v Q k ≤ (∏ i ∈ range k, b i) * Q.trace * (v ⬝ᵥ v) / (m + 1) := by
  have wD (i) : weight μ A Q k i ∈ 𝒟 := by
    induction hd : k - i generalizing i with
    | zero => rw [weight, if_neg (by omega)]; exact hQD
    | succ d ih => rw [weight_of_lt (by omega)]; exact hpull i _ (ih (i + 1) (by omega))
  choose p h1 h2 h3 h4 using fun i => exists_keep (weight_posSemidef h hQ k (i + 1)) m
  have hD (i) : Polynomial.aeval (weight μ A Q k (i + 1)) (p i) ∈ 𝒟 := Algebra.adjoin_le (Set.singleton_subset_iff.2 (wD (i + 1))) (Polynomial.aeval_mem_adjoin_singleton ℝ _)
  refine ⟨_, fun i => ⟨h1 i, h2 i, h3 i, hD i⟩, ?_⟩
  rw [meanError_eq h 𝒟 comm hpull hQ hQD hD h1 h2 v]
  exact sum_loss_le h hQ k m _ h1 h2 v h4

variable {X : Type*} [Fintype X] [DecidableEq X] {F : ℕ → Ω → X → ℝ}

/-- The mean over all inputs. -/
@[expose] public noncomputable def mean (g : X → ℝ) : ℝ := (∑ x, g x) / Fintype.card X

/-- The step that multiplies by `f`. -/
private def multiplyBy (f : X → ℝ) : X → X → ℝ := fun s t => if s = t then f s else 0

private theorem of_multiplyBy (f : X → ℝ) : of (multiplyBy f) = diagonal f := rfl

/-- Multiply by one factor after the other, and simplify after each. -/
@[expose] public noncomputable def productEstimate (f : ℕ → X → ℝ) (P : ℕ → Matrix X X ℝ) : ℕ → X → ℝ
  | 0 => 1
  | n + 1 => P n *ᵥ (f n * productEstimate f P n)

private theorem simplified_diagonal (f : ℕ → X → ℝ) (P : ℕ → Matrix X X ℝ) (n : ℕ) :
    simplified (fun i => multiplyBy (f i)) P 1 n = productEstimate f P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [simplified, productEstimate, ih]; congr 1; funext x; exact mulVec_diagonal _ _ _

private theorem run_diagonal (f : ℕ → X → ℝ) (n : ℕ) : run (fun i => multiplyBy (f i)) 1 n = ∏ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih, prod_range_succ, mul_comm]; funext x; exact mulVec_diagonal _ _ _

/-- Independent random functions on `X`, whose squares have a mean of at most `b i` at each input. -/
public structure RandomFactors (μ : Measure Ω) (F : ℕ → Ω → X → ℝ) (b : ℕ → ℝ) : Prop where
  measurable : ∀ i, Measurable (F i)
  memLp : ∀ i x, MemLp (fun ω => F i ω x) 2 μ
  indep : iIndepFun F μ
  nonneg : ∀ i, 0 ≤ b i
  sq_le : ∀ i x, ∫ ω, F i ω x ^ 2 ∂μ ≤ b i

private theorem RandomFactors.steps (h : RandomFactors μ F b) : RandomSteps μ (fun i ω => multiplyBy (F i ω)) b := by
  have md : Measurable fun f : X → ℝ => multiplyBy f := by
    refine measurable_pi_lambda _ fun s => measurable_pi_lambda _ fun t => ?_
    simp only [multiplyBy]; split_ifs <;> fun_prop
  have e (i : ℕ) (x : X → ℝ) (ω : Ω) : (of (multiplyBy (F i ω)) *ᵥ x) ⬝ᵥ (of (multiplyBy (F i ω)) *ᵥ x) = ∑ s, x s ^ 2 * F i ω s ^ 2 := by
    refine sum_congr rfl fun s _ => ?_
    rw [show (of (multiplyBy (F i ω)) *ᵥ x) s = F i ω s * x s from mulVec_diagonal _ _ _]; ring
  have e' (i : ℕ) (x : X → ℝ) (ω : Ω) : (x ᵥ* of (multiplyBy (F i ω))) ⬝ᵥ (x ᵥ* of (multiplyBy (F i ω))) = ∑ s, x s ^ 2 * F i ω s ^ 2 := by
    refine sum_congr rfl fun s _ => ?_
    rw [show (x ᵥ* of (multiplyBy (F i ω))) s = x s * F i ω s from vecMul_diagonal _ _ _]; ring
  have bd (i : ℕ) (x : X → ℝ) : ∫ ω, ∑ s, x s ^ 2 * F i ω s ^ 2 ∂μ ≤ b i * (x ⬝ᵥ x) := by
    rw [integral_finsetSum _ fun s _ => (h.memLp i s).integrable_sq.const_mul _, dotProduct, mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [integral_const_mul]
    nlinarith [h.sq_le i s, sq_nonneg (x s)]
  refine ⟨fun i => md.comp (h.measurable i), fun i s t => ?_, h.indep.comp (fun _ f => multiplyBy f) fun _ => md, h.nonneg, fun i x => ?_, fun i x => ?_⟩
  · simp only [multiplyBy]
    split_ifs
    · exact h.memLp i s
    · exact memLp_const 0
  · simp only [e]; exact bd i x
  · simp only [e']; exact bd i x

private noncomputable def meanForm (X : Type*) [Fintype X] : Matrix X X ℝ := vecMulVec (fun _ => (Fintype.card X : ℝ)⁻¹) fun _ => (Fintype.card X : ℝ)⁻¹

private theorem meanForm_posSemidef : (meanForm X).PosSemidef := by
  simpa [meanForm] using posSemidef_vecMulVec_self_star (fun _ : X => (Fintype.card X : ℝ)⁻¹)

private theorem form_mean (g : X → ℝ) : g ⬝ᵥ (meanForm X *ᵥ g) = mean g ^ 2 := by
  simp only [meanForm, dotProduct, mulVec, vecMulVec_apply, mean, mul_assoc, ← mul_sum, ← sum_mul]; ring

private theorem meanError_diagonal (P : ℕ → Matrix X X ℝ) (k : ℕ) :
    meanError μ (fun i ω => multiplyBy (F i ω)) P 1 (meanForm X) k =
      ∫ ω, (mean (∏ i ∈ range k, F i ω) - mean (productEstimate (fun i => F i ω) P k)) ^ 2 ∂μ := by
  simp only [meanError, form_mean]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have h1 := run_diagonal (fun i => F i ω) k
  have h2 := simplified_diagonal (fun i => F i ω) P k
  simp only [h1, h2, mean, Pi.sub_apply, sum_sub_distrib, sub_div]

private theorem trace_meanForm [Nonempty X] : (meanForm X).trace * ((1 : X → ℝ) ⬝ᵥ 1) = 1 := by
  have : (Fintype.card X : ℝ) ≠ 0 := by simp
  simp [meanForm, trace, Matrix.diag, vecMulVec_apply, dotProduct]

/-- **Products of random functions.** The mean over all inputs of a product of `k` independent random functions is estimated with states that keep `m`
directions. The mean squared error is at most `k ∏ b / (m + 1)`. -/
public theorem exists_product_estimate [Nonempty X] (h : RandomFactors μ F b) (k m : ℕ) :
    ∃ P : ℕ → Matrix X X ℝ, (∀ i, (P i)ᵀ = P i ∧ P i * P i = P i ∧ (P i).rank ≤ m) ∧
      ∫ ω, (mean (∏ i ∈ range k, F i ω) - mean (productEstimate (fun i => F i ω) P k)) ^ 2 ∂μ ≤ k * ((∏ i ∈ range k, b i) / (m + 1)) := by
  obtain ⟨P, hP, e⟩ := exists_simplification h.steps meanForm_posSemidef k m 1
  refine ⟨P, hP, ?_⟩
  rwa [meanError_diagonal, mul_assoc (∏ i ∈ range k, b i), trace_meanForm, mul_one] at e

private def shiftInvariant (G : Type*) [Fintype G] [DecidableEq G] [AddCommGroup G] : Subalgebra ℝ (Matrix G G ℝ) where
  carrier := {M | ∀ g x y, M (x + g) (y + g) = M x y}
  mul_mem' {M N} hM hN g x y := by
    simp only [mul_apply]
    rw [← Equiv.sum_comp (Equiv.addRight g) fun z => M (x + g) z * N z (y + g)]
    exact sum_congr rfl fun z _ => by simp only [Equiv.coe_addRight]; rw [hM, hN]
  add_mem' hM hN g x y := by simp only [Matrix.add_apply]; rw [hM, hN]
  algebraMap_mem' r g x y := by simp [algebraMap_matrix_apply]

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

private theorem shiftInvariant_comm (M : Matrix G G ℝ) (hM : M ∈ shiftInvariant G) (N : Matrix G G ℝ) (hN : N ∈ shiftInvariant G) : M * N = N * M := by
  ext x y
  simp only [mul_apply]
  rw [← Equiv.sum_comp (Equiv.subLeft (x + y)) fun z => M x z * N z y]
  refine sum_congr rfl fun z _ => ?_
  rw [Equiv.subLeft_apply, ← hM (z - x) x, ← hN (z - y) (x + y - z), mul_comm]
  congr 2 <;> abel

/-- **With shifts as symmetry the factor `k` goes away.** Here the inputs form a finite commutative group, and the second moments of each factor do not
change if both inputs are shifted. Bits with random signs are the main case. -/
public theorem exists_product_estimate_of_shift {F : ℕ → Ω → G → ℝ} (h : RandomFactors μ F b)
    (hs : ∀ i g x y, ∫ ω, F i ω (x + g) * F i ω (y + g) ∂μ = ∫ ω, F i ω x * F i ω y ∂μ) (k m : ℕ) :
    ∃ P : ℕ → Matrix G G ℝ, (∀ i, (P i)ᵀ = P i ∧ P i * P i = P i ∧ (P i).rank ≤ m ∧ ∀ g x y, P i (x + g) (y + g) = P i x y) ∧
      ∫ ω, (mean (∏ i ∈ range k, F i ω) - mean (productEstimate (fun i => F i ω) P k)) ^ 2 ∂μ ≤ (∏ i ∈ range k, b i) / (m + 1) := by
  have pl (i : ℕ) (M : Matrix G G ℝ) (x y : G) : pull μ (fun ω => multiplyBy (F i ω)) M x y = M x y * ∫ ω, F i ω x * F i ω y ∂μ := by
    rw [pull, of_apply, ← integral_const_mul]
    congr 1; funext ω
    rw [of_multiplyBy, diagonal_transpose, mul_diagonal, diagonal_mul]; ring
  obtain ⟨P, hP, e⟩ := exists_simplification_of_symmetry h.steps (shiftInvariant G) shiftInvariant_comm
    (fun i M hM g x y => by rw [pl, pl, hs, hM]) meanForm_posSemidef (fun g x y => by simp [meanForm, vecMulVec_apply]) k m 1
  refine ⟨P, hP, ?_⟩
  rwa [meanError_diagonal, mul_assoc (∏ i ∈ range k, b i), trace_meanForm, mul_one] at e

/-! ### Without symmetry -/

/-- An inverse of the positive part of a symmetric matrix. -/
private theorem exists_inverse_posPart {C : Matrix ι ι ℝ} (hC : C.IsHermitian) :
    ∃ X : Matrix ι ι ℝ, X.PosSemidef ∧ X * C * X = X ∧ X * C = C * X ∧ C.trace ≤ (C * X * C).trace := by
  classical
  let e := hC.eigenvalues
  let φ := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hC.eigenvectorUnitary
  have hφ : C = φ (diagonal e) := by simpa [φ, e, Function.comp_def] using hC.spectral_theorem
  let g : ι → ℝ := fun i => if 0 < e i then (e i)⁻¹ else 0
  have hU (d : ι → ℝ) : φ (diagonal d) = (hC.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal d * (hC.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ := by
    simp [φ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  have ht (d : ι → ℝ) : (φ (diagonal d)).trace = ∑ i, d i := by
    rw [hU, trace_mul_comm, ← Matrix.mul_assoc, ← star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  refine ⟨φ (diagonal g), ?_, ?_, ?_, ?_⟩
  · rw [hU]
    refine PosSemidef.mul_mul_conjTranspose_same (PosSemidef.diagonal fun i => ?_) _
    simp only [g, Pi.zero_apply]
    split_ifs with h
    · exact (inv_pos.2 h).le
    · exact le_rfl
  · conv_lhs => rw [hφ]
    rw [← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2; funext i; simp only [g]
    split_ifs with h
    · field_simp
    · simp
  · conv_lhs => rw [hφ]
    conv_rhs => rw [hφ]
    rw [← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2; funext i; ring
  · conv_lhs => rw [hφ]
    conv_rhs => rw [hφ]
    rw [← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal, ht, ht]
    refine sum_le_sum fun i _ => ?_
    simp only [g]
    split_ifs with h
    · exact le_of_eq (by field_simp)
    · simpa using not_lt.1 h

/-- **One simplification that fits the state.** Let `S` hold the second moments of the state and `W` the weights of the steps still to come. Some projection of rank at
most `m`, in general not an orthogonal one, leaves a rest that is uncorrelated with what it keeps (`P * S = S * Pᵀ`), and loses at most `trace W / (m + 1)` for each unit
of mean squared length that it removes. -/
public theorem exists_split {S W : Matrix ι ι ℝ} (hS : S.PosSemidef) (hW : W.PosSemidef) (m : ℕ) : ∃ P : Matrix ι ι ℝ,
    P * P = P ∧ P.rank ≤ m ∧ P * S = S * Pᵀ ∧ (W * ((1 - P) * S)).trace ≤ W.trace / (m + 1) * ((1 - P) * S).trace := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hS.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hB
  set c := W.trace / (m + 1) with hc
  have hWt : Wᵀ = W := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hW.1
  set T : Matrix ι ι ℝ := W - c • 1 with hT
  have hTt : Tᵀ = T := by rw [hT, transpose_sub, hWt, transpose_smul, transpose_one]
  set C : Matrix ι ι ℝ := B * T * Bᵀ with hC
  have hCh : C.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hC]
    simp only [transpose_mul, transpose_transpose, hTt, Matrix.mul_assoc]
  obtain ⟨X, x0, x1, x2, x3⟩ := exists_inverse_posPart hCh
  have hXt : Xᵀ = X := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using x0.1
  let P : Matrix ι ι ℝ := Bᵀ * X * B * T
  have hPS : P * S = Bᵀ * (X * C) * B := by simp only [P, hB, hC, Matrix.mul_assoc]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · calc P * P = Bᵀ * (X * C * X) * B * T := by simp only [P, hC, Matrix.mul_assoc]
      _ = P := by rw [x1]
  · obtain ⟨p, -, -, h3, h4⟩ := exists_keep hW m
    set K := Polynomial.aeval W p with hK
    refine le_trans ?_ ((rank_mul_le_left K P).trans h3)
    have ker : LinearMap.ker (K * P).mulVecLin ≤ LinearMap.ker P.mulVecLin := by
      intro x hx
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
      rw [← mulVec_mulVec] at hx
      have a := h4 (P *ᵥ x)
      rw [sub_mulVec, one_mulVec, hx, sub_zero] at a
      have b : (P *ᵥ x) ⬝ᵥ (T *ᵥ (P *ᵥ x)) = (B *ᵥ (T *ᵥ x)) ⬝ᵥ (X *ᵥ (B *ᵥ (T *ᵥ x))) := by
        have q : Pᵀ * T * P = (B * T)ᵀ * X * (B * T) := by
          calc Pᵀ * T * P = T * Bᵀ * (X * C * X) * B * T := by
                simp only [P, hC, transpose_mul, transpose_transpose, hTt, hXt, Matrix.mul_assoc]
            _ = _ := by rw [x1]; simp only [transpose_mul, hTt, Matrix.mul_assoc]
        have l (M : Matrix ι ι ℝ) (N : Matrix ι ι ℝ) : (M *ᵥ x) ⬝ᵥ (N *ᵥ (M *ᵥ x)) = x ⬝ᵥ ((Mᵀ * N * M) *ᵥ x) := by
          rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
        rw [l, q, ← l, ← mulVec_mulVec]
      have d : (P *ᵥ x) ⬝ᵥ (T *ᵥ (P *ᵥ x)) ≤ 0 := by
        rw [hT, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
        linarith
      have z := x0.dotProduct_mulVec_nonneg (B *ᵥ (T *ᵥ x))
      rw [star_trivial] at z
      have z' : star (B *ᵥ (T *ᵥ x)) ⬝ᵥ (X *ᵥ (B *ᵥ (T *ᵥ x))) = 0 := by rw [star_trivial]; linarith
      have := (x0.dotProduct_mulVec_zero_iff _).1 z'
      simp only [P, ← mulVec_mulVec, this, mulVec_zero]
    have r1 := (K * P).mulVecLin.finrank_range_add_finrank_ker
    have r2 := P.mulVecLin.finrank_range_add_finrank_ker
    have r3 := Submodule.finrank_mono ker
    simp only [rank]
    omega
  · rw [hPS, x2]; simp only [P, hB, hC, transpose_mul, transpose_transpose, hTt, hXt, Matrix.mul_assoc]
  · have k : (T * ((1 - P) * S)).trace ≤ 0 := by
      have e1 : (T * S).trace = C.trace := by rw [hB, hC, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
      have e2 : (T * (P * S)).trace = (C * X * C).trace := by
        rw [hPS, ← Matrix.mul_assoc, trace_mul_comm, hC]; simp only [Matrix.mul_assoc]
      rw [Matrix.sub_mul 1 P S, Matrix.one_mul, Matrix.mul_sub, trace_sub, e1, e2]; linarith
    have k' : c • (1 : Matrix ι ι ℝ) * ((1 - P) * S) = c • ((1 - P) * S) := by simp
    rw [hT, Matrix.sub_mul, trace_sub, k', trace_smul, smul_eq_mul] at k
    linarith


/-- The second moments of the simplified state after step `i`, before it is simplified again. -/
@[expose] public noncomputable def moment (μ : Measure Ω) (A : ℕ → Ω → ι → ι → ℝ) (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) (i : ℕ) : Matrix ι ι ℝ :=
  of fun s t => ∫ ω, (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i) s * (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i) t ∂μ

private theorem memLp_before (h : RandomSteps μ A b) (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) (i : ℕ) (s : ι) :
    MemLp (fun ω => (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i) s) 2 μ :=
  memLp_step (h.memLp i) (memLp_states h P v i).2 ((indep_sub h P v i).comp measurable_id measurable_snd) s

private theorem integral_moment (h : RandomSteps μ A b) (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) (i : ℕ) (N : Matrix ι ι ℝ) :
    ∫ ω, (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i) ⬝ᵥ (N *ᵥ (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i)) ∂μ =
      (N * moment μ A P v i).trace := by
  have m := memLp_before h P v i
  have int (s t : ι) := (m t).integrable_mul (m s)
  simp only [Pi.mul_def] at int
  simp only [trace, Matrix.diag, mul_apply, moment, of_apply, dotProduct, mulVec, mul_sum] at int ⊢
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => ((int s t).const_mul (N s t)).congr (Filter.Eventually.of_forall fun ω => by simp only [← mul_sum]; ring)]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun t _ => ((int s t).const_mul (N s t)).congr (Filter.Eventually.of_forall fun ω => by simp only [← mul_sum]; ring)]
  refine sum_congr rfl fun t _ => ?_
  rw [← integral_const_mul]
  congr 1; funext ω; simp only [← mul_sum]; ring

private theorem moment_posSemidef (h : RandomSteps μ A b) (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) (i : ℕ) : (moment μ A P v i).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext s t
    simp only [conjTranspose_apply, star_trivial, moment, of_apply]
    congr 1; funext ω; ring
  · have e : (vecMulVec x x * moment μ A P v i).trace = x ⬝ᵥ (moment μ A P v i *ᵥ x) := by
      rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]
    rw [star_trivial, ← e, ← integral_moment h]
    refine integral_nonneg fun ω => ?_
    generalize of (A i ω) *ᵥ simplified (fun i => A i ω) P v i = w
    have : w ⬝ᵥ (vecMulVec x x *ᵥ w) = (x ⬝ᵥ w) * (x ⬝ᵥ w) := by
      simp only [dotProduct, mulVec, vecMulVec_apply, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
    simp only [this]; exact mul_self_nonneg _

private theorem before_le (h : RandomSteps μ A b) (P : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) (i : ℕ) :
    ∫ ω, (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i) ⬝ᵥ (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i) ∂μ ≤ b i * size μ A P v i := by
  have mG := (memLp_states h P v i).2
  have iG : IndepFun (A i) (fun ω => simplified (fun i => A i ω) P v i) μ := (indep_sub h P v i).comp measurable_id measurable_snd
  have a := integral_form (h.memLp i) mG mG (iG.comp measurable_id (measurable_id.prodMk measurable_id)) 1
  simp only [one_mulVec] at a
  rw [a.2, size, ← integral_const_mul]
  have g1 := integrable_form mG mG (1 : Matrix ι ι ℝ)
  simp only [one_mulVec] at g1
  refine integral_mono (integrable_form mG mG _) (g1.const_mul _) fun ω => ?_
  have := (integral_form (h.memLp i) (x := fun _ => simplified (fun i => A i ω) P v i) (y := fun _ => simplified (fun i => A i ω) P v i)
    (fun s => memLp_const _) (fun s => memLp_const _) (indepFun_const_right _ _) 1).2
  simp only [one_mulVec] at this
  rw [integral_const, probReal_univ, one_smul] at this
  simp only
  rw [← this]; exact h.col_le i _

/-- **Without any symmetry the errors of the steps do not mix,** if each projection fits the second moments of the state that it simplifies. -/
public theorem meanError_eq_of_moment (h : RandomSteps μ A b) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) {k : ℕ} {P : ℕ → Matrix ι ι ℝ} (v : ι → ℝ)
    (hP : ∀ i < k, P i * P i = P i) (hS : ∀ i < k, P i * moment μ A P v i = moment μ A P v i * (P i)ᵀ) :
    meanError μ A P v Q k = ∑ i ∈ range k, loss μ A P v (weight μ A Q k (i + 1)) i := by
  have mD (n : ℕ) (s) : MemLp (fun ω => (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n) s) 2 μ :=
    ((memLp_states h P v n).1 s).sub ((memLp_states h P v n).2 s)
  have mG (n : ℕ) := (memLp_states h P v n).2
  have iD (n : ℕ) : IndepFun (A n) (fun ω => run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n) μ :=
    (indep_sub h P v n).comp measurable_id measurable_fst
  -- the error and the simplified state are uncorrelated
  have inv (n : ℕ) (hn : n ≤ k) : ∀ N : Matrix ι ι ℝ, ∫ ω, (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n) ⬝ᵥ
      (N *ᵥ simplified (fun i => A i ω) P v n) ∂μ = 0 := by
    induction n with
    | zero => intro N; simp [run, simplified]
    | succ n ih =>
      intro N
      have e (ω : Ω) : (run (fun i => A i ω) v (n + 1) - simplified (fun i => A i ω) P v (n + 1)) ⬝ᵥ (N *ᵥ simplified (fun i => A i ω) P v (n + 1))
          = (of (A n ω) *ᵥ (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n)) ⬝ᵥ
            ((N * P n) *ᵥ (of (A n ω) *ᵥ simplified (fun i => A i ω) P v n)) +
            (of (A n ω) *ᵥ simplified (fun i => A i ω) P v n) ⬝ᵥ (((1 - P n)ᵀ * (N * P n)) *ᵥ (of (A n ω) *ᵥ simplified (fun i => A i ω) P v n)) := by
        rw [error_succ, add_dotProduct, simplified, mulVec_mulVec, ← mulVec_mulVec _ (1 - P n)ᵀ, dotProduct_mulVec _ (1 - P n)ᵀ, vecMul_transpose]
      simp only [e]
      have a := integral_form (h.memLp n) (mD n) (mG n) (indep_sub h P v n) (N * P n)
      have z : (1 - P n)ᵀ * (N * P n) * moment μ A P v n = (1 - P n)ᵀ * N * (P n * moment μ A P v n) := by simp only [Matrix.mul_assoc]
      have z' : P n * moment μ A P v n * (1 - P n)ᵀ = 0 := by
        rw [transpose_sub, transpose_one, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, ← hS n (by omega), ← Matrix.mul_assoc, hP n (by omega), sub_self]
      rw [integral_add a.1 (integrable_form (memLp_before h P v n) (memLp_before h P v n) _), a.2, ih (by omega), zero_add, integral_moment h, z,
        Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, z', Matrix.mul_zero, trace_zero]
  have step (n : ℕ) (hn : n < k) : meanError μ A P v (weight μ A Q k (n + 1)) (n + 1) =
      meanError μ A P v (weight μ A Q k n) n + loss μ A P v (weight μ A Q k (n + 1)) n := by
    set M := weight μ A Q k (n + 1) with hM
    have a1 := integral_form (h.memLp n) (mD n) (mD n) ((iD n).comp measurable_id (measurable_id.prodMk measurable_id)) M
    have a2 := integral_form (h.memLp n) (mD n) (mG n) (indep_sub h P v n) (M * (1 - P n))
    have mz := memLp_mulVec (1 - P n) (memLp_before h P v n)
    have a3 := integrable_form mz mz M
    have hs : Mᵀ = M := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using (weight_posSemidef h hQ k (n + 1)).1
    simp only [meanError, error_succ, form_add_symm hs]
    have r (ω : Ω) : (of (A n ω) *ᵥ (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n)) ⬝ᵥ
        (M *ᵥ ((1 - P n) *ᵥ (of (A n ω) *ᵥ simplified (fun i => A i ω) P v n))) =
        (of (A n ω) *ᵥ (run (fun i => A i ω) v n - simplified (fun i => A i ω) P v n)) ⬝ᵥ
        ((M * (1 - P n)) *ᵥ (of (A n ω) *ᵥ simplified (fun i => A i ω) P v n)) := by rw [mulVec_mulVec _ M]
    simp only [r]
    rw [integral_three a1.1 a2.1 a3, a1.2, a2.2, inv n hn.le, weight_of_lt hn]
    simp only [loss, ← hM, mul_zero, add_zero]
  have main (n : ℕ) (hn : n ≤ k) : meanError μ A P v (weight μ A Q k n) n = ∑ i ∈ range n, loss μ A P v (weight μ A Q k (i + 1)) i := by
    induction n with
    | zero => simp [meanError_zero]
    | succ n ih => rw [step n (by omega), ih (by omega), sum_range_succ]
  simpa [weight_self] using main k le_rfl

private theorem simplified_congr (a : ℕ → ι → ι → ℝ) {P P' : ℕ → Matrix ι ι ℝ} (v : ι → ℝ) {n : ℕ} (e : ∀ i < n, P i = P' i) :
    simplified a P v n = simplified a P' v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [simplified, simplified, ih fun i hi => e i (by omega), e n (by omega)]

/-- Projections that fit the state can be chosen one after the other. -/
private theorem exists_fitting (h : RandomSteps μ A b) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (k m : ℕ) (v : ι → ℝ) (n : ℕ) :
    ∃ P : ℕ → Matrix ι ι ℝ, (∀ i, P i * P i = P i ∧ (P i).rank ≤ m) ∧ ∀ i < n, P i * moment μ A P v i = moment μ A P v i * (P i)ᵀ ∧
      (weight μ A Q k (i + 1) * ((1 - P i) * moment μ A P v i)).trace ≤ (weight μ A Q k (i + 1)).trace / (m + 1) * ((1 - P i) * moment μ A P v i).trace := by
  induction n with
  | zero => exact ⟨fun _ => 0, fun i => by simp, by simp⟩
  | succ n ih =>
    obtain ⟨P, h1, h2⟩ := ih
    obtain ⟨p, p1, p2, p3, p4⟩ := exists_split (moment_posSemidef h P v n) (weight_posSemidef h hQ k (n + 1)) m
    have e (i : ℕ) (hi : i ≤ n) : moment μ A (Function.update P n p) v i = moment μ A P v i := by
      simp only [moment]
      have (ω : Ω) := simplified_congr (fun i => A i ω) (P := Function.update P n p) (P' := P) v (n := i)
        fun j hj => Function.update_of_ne (by omega) _ _
      simp only [this]
    refine ⟨Function.update P n p, fun i => ?_, fun i hi => ?_⟩
    · rcases eq_or_ne i n with rfl | hn
      · simpa using ⟨p1, p2⟩
      · simpa [Function.update_of_ne hn] using h1 i
    · rw [e i (by omega)]
      rcases eq_or_ne i n with rfl | hn
      · simpa using ⟨p3, p4⟩
      · simpa [Function.update_of_ne hn] using h2 i (by omega)

/-- **The number of steps does not matter, with or without symmetry.** For independent random steps there are projections of rank at most `m`, chosen from the start and the
laws of the steps, for which the mean error after `k` steps is at most `1 / (m + 1)` times the scale. -/
public theorem exists_simplification_of_moment (h : RandomSteps μ A b) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (k m : ℕ) (v : ι → ℝ) :
    ∃ P : ℕ → Matrix ι ι ℝ, (∀ i, P i * P i = P i ∧ (P i).rank ≤ m) ∧
      meanError μ A P v Q k ≤ (∏ i ∈ range k, b i) * Q.trace * (v ⬝ᵥ v) / (m + 1) := by
  obtain ⟨P, h1, h2⟩ := exists_fitting h hQ k m v k
  refine ⟨P, h1, ?_⟩
  rw [meanError_eq_of_moment h hQ v (fun i _ => (h1 i).1) fun i hi => (h2 i hi).1]
  have mp : (0 : ℝ) < m + 1 := by positivity
  let R : ℕ → ℝ := fun i => (∏ j ∈ Ico i k, b j) * Q.trace * size μ A P v i / (m + 1)
  have st (i : ℕ) (hi : i ∈ range k) : loss μ A P v (weight μ A Q k (i + 1)) i ≤ R i - R (i + 1) := by
    have hi := mem_range.1 hi
    obtain ⟨s1, s2⟩ := h2 i hi
    set W := weight μ A Q k (i + 1) with hW
    set S := moment μ A P v i with hS
    have t0 : 0 ≤ W.trace := (weight_posSemidef h hQ k (i + 1)).trace_nonneg
    have pz : P i * S * (1 - P i)ᵀ = 0 := by
      rw [transpose_sub, transpose_one, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, ← s1, ← Matrix.mul_assoc, (h1 i).1, sub_self]
    have q : (1 - P i) * S * (1 - P i)ᵀ = (1 - P i) * S := by
      have : S * (1 - P i)ᵀ = (1 - P i) * S := by rw [transpose_sub, transpose_one, Matrix.mul_sub, Matrix.mul_one, ← s1, Matrix.sub_mul, Matrix.one_mul]
      rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, Matrix.sub_mul 1 (P i) (1 - P i), Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, (h1 i).1, sub_self, sub_zero]
    have l : loss μ A P v W i = (W * ((1 - P i) * S)).trace := by
      have r (ω : Ω) : ((1 - P i) *ᵥ (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i)) ⬝ᵥ (W *ᵥ ((1 - P i) *ᵥ (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i))) =
          (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i) ⬝ᵥ (((1 - P i)ᵀ * (W * (1 - P i))) *ᵥ (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i)) := by
        rw [← mulVec_mulVec _ (1 - P i)ᵀ, dotProduct_mulVec _ (1 - P i)ᵀ, vecMul_transpose, mulVec_mulVec _ W]
      simp only [loss, r]
      rw [integral_moment h, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P i), q]
    have z : size μ A P v (i + 1) = (P i * S).trace := by
      have r (ω : Ω) : simplified (fun i => A i ω) P v (i + 1) ⬝ᵥ simplified (fun i => A i ω) P v (i + 1) =
          (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i) ⬝ᵥ (((P i)ᵀ * P i) *ᵥ (of (A i ω) *ᵥ simplified (fun i => A i ω) P v i)) := by
        rw [simplified, ← mulVec_mulVec, dotProduct_mulVec _ (P i)ᵀ, vecMul_transpose]
      simp only [size, r]
      rw [integral_moment h, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, ← s1, ← Matrix.mul_assoc, (h1 i).1]
    have y : S.trace ≤ b i * size μ A P v i := by
      have := integral_moment h P v i 1
      rw [Matrix.one_mul] at this
      rw [← this]
      simp only [one_mulVec]
      exact before_le h P v i
    have x : ((1 - P i) * S).trace = S.trace - size μ A P v (i + 1) := by rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, z]
    have x0 : 0 ≤ ((1 - P i) * S).trace := by
      have := ((moment_posSemidef h P v i).mul_mul_conjTranspose_same (1 - P i)).trace_nonneg
      rwa [conjTranspose_eq_transpose_of_trivial, ← hS, q] at this
    rw [l]
    refine s2.trans ?_
    have g1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (trace_weight_le h hQ k (i + 1)) mp.le) x0
    refine g1.trans ?_
    have c0 : 0 ≤ (∏ j ∈ Ico (i + 1) k, b j) * Q.trace / (m + 1) :=
      div_nonneg (mul_nonneg (prod_nonneg fun j _ => h.nonneg j) hQ.trace_nonneg) mp.le
    have g2 := mul_le_mul_of_nonneg_left (show ((1 - P i) * S).trace ≤ b i * size μ A P v i - size μ A P v (i + 1) by rw [x]; linarith) c0
    refine g2.trans (le_of_eq ?_)
    simp only [R]
    rw [prod_eq_prod_Ico_succ_bot hi]; ring
  refine (sum_le_sum st).trans ?_
  rw [sum_range_sub']
  have r0 : 0 ≤ R k := by
    refine div_nonneg (mul_nonneg (mul_nonneg (prod_nonneg fun j _ => h.nonneg j) hQ.trace_nonneg) ?_) mp.le
    exact integral_nonneg fun ω => sum_nonneg fun s _ => mul_self_nonneg _
  have : R 0 = (∏ i ∈ range k, b i) * Q.trace * (v ⬝ᵥ v) / (m + 1) := by simp [R, size, simplified]
  linarith


/-- **Products of random functions, with no factor `k`.** For all independent factors with mean squares of at most `b i`, the mean squared error is at most
`∏ b / (m + 1)`. -/
public theorem exists_product_estimate_of_moment [Nonempty X] (h : RandomFactors μ F b) (k m : ℕ) :
    ∃ P : ℕ → Matrix X X ℝ, (∀ i, P i * P i = P i ∧ (P i).rank ≤ m) ∧
      ∫ ω, (mean (∏ i ∈ range k, F i ω) - mean (productEstimate (fun i => F i ω) P k)) ^ 2 ∂μ ≤ (∏ i ∈ range k, b i) / (m + 1) := by
  obtain ⟨P, hP, e⟩ := exists_simplification_of_moment h.steps meanForm_posSemidef k m 1
  refine ⟨P, hP, ?_⟩
  rwa [meanError_diagonal, mul_assoc (∏ i ∈ range k, b i), trace_meanForm, mul_one] at e

private theorem run_multiplyBy (f : ℕ → X → ℝ) (v : X → ℝ) (n : ℕ) (x : X) : run (fun i => multiplyBy (f i)) v n x = (∏ i ∈ range n, f i x) * v x := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [run, of_multiplyBy, mulVec_diagonal, ih, prod_range_succ]; ring

/-- Factors with a bound for each input, rescaled to steps with the bound `1`. Projections for the rescaled steps give projections for the factors, with the same error. -/
private theorem exists_rescaled [Nonempty X] (hm : ∀ i, Measurable (F i)) (hF : ∀ i x, MemLp (fun ω => F i ω x) 2 μ) (hi : iIndepFun F μ)
    {β : ℕ → X → ℝ} (β0 : ∀ i x, 0 < β i x) (hβ : ∀ i x, ∫ ω, F i ω x ^ 2 ∂μ ≤ β i x) (k : ℕ) :
    ∃ (A : ℕ → Ω → X → X → ℝ) (Q : Matrix X X ℝ) (u : X → ℝ), RandomSteps μ A (fun _ => 1) ∧ Q.PosSemidef ∧
      Q.trace * (u ⬝ᵥ u) = mean (fun x => √(∏ i ∈ range k, β i x)) ^ 2 ∧
      ∀ P : ℕ → Matrix X X ℝ, (∀ i, P i * P i = P i) → ∃ P' : ℕ → Matrix X X ℝ, (∀ i, P' i * P' i = P' i ∧ (P' i).rank ≤ (P i).rank) ∧
        ∫ ω, (mean (∏ i ∈ range k, F i ω) - mean (productEstimate (fun i => F i ω) P' k)) ^ 2 ∂μ = meanError μ A P u Q k := by
  let r : ℕ → X → ℝ := fun i x => √(β i x)
  have r0 (i x) : 0 < r i x := Real.sqrt_pos.2 (β0 i x)
  let F' : ℕ → Ω → X → ℝ := fun i ω x => F i ω x / r i x
  have h' : RandomFactors μ F' fun _ => 1 := by
    have md (i : ℕ) : Measurable fun f : X → ℝ => fun x => f x / r i x := by fun_prop
    refine ⟨fun i => (md i).comp (hm i), fun i x => ?_, hi.comp (fun i f x => f x / r i x) md, fun _ => zero_le_one, fun i x => ?_⟩
    · simpa [F', div_eq_mul_inv] using (hF i x).mul_const (r i x)⁻¹
    · simp only [F', div_pow, integral_div]
      rw [div_le_one (by have := r0 i x; positivity), Real.sq_sqrt (β0 i x).le]; exact hβ i x
  -- the start, and the scale of the state after `n` steps
  let u : X → ℝ := fun x => √(∏ i ∈ range k, r i x)
  have pr (n x) : 0 < ∏ i ∈ range n, r i x := prod_pos fun i _ => r0 i x
  have u0 (x) : 0 < u x := Real.sqrt_pos.2 (pr k x)
  have uu (x) : u x * u x = ∏ i ∈ range k, r i x := Real.mul_self_sqrt (pr k x).le
  let d : ℕ → X → ℝ := fun n x => u x / ∏ i ∈ range n, r i x
  have d0 (n x) : d n x ≠ 0 := (div_pos (u0 x) (pr n x)).ne'
  let w : X → ℝ := fun x => u x / Fintype.card X
  have hQ : (vecMulVec w w).PosSemidef := by simpa using posSemidef_vecMulVec_self_star w
  refine ⟨_, _, u, h'.steps, hQ, ?_, fun P hP => ?_⟩
  · have a : u ⬝ᵥ u = ∑ x, √(∏ i ∈ range k, β i x) := by
      refine sum_congr rfl fun x _ => ?_
      rw [uu, Real.sqrt_prod _ fun i _ => (β0 i x).le]
    have b : (vecMulVec w w).trace = (u ⬝ᵥ u) / (Fintype.card X : ℝ) ^ 2 := by
      simp only [trace_vecMulVec, dotProduct, w, sum_div]
      exact sum_congr rfl fun x _ => by ring
    rw [b, a, mean]; ring
  let D : ℕ → Matrix X X ℝ := fun n => diagonal (d n)
  let D' : ℕ → Matrix X X ℝ := fun n => diagonal fun x => (d n x)⁻¹
  have DD (n) : D n * D' n = 1 := by
    simp only [D, D', diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext x; exact mul_inv_cancel₀ (d0 n x)
  let P' : ℕ → Matrix X X ℝ := fun n => D' (n + 1) * P n * D (n + 1)
  have st (ω : Ω) (n : ℕ) : simplified (fun i => multiplyBy (F' i ω)) P u n = D n *ᵥ productEstimate (fun i => F i ω) P' n := by
    induction n with
    | zero => funext x; simp [simplified, productEstimate, D, d, mulVec_diagonal]
    | succ n ih =>
      have s : of (multiplyBy (F' n ω)) *ᵥ (D n *ᵥ productEstimate (fun i => F i ω) P' n) = D (n + 1) *ᵥ (F n ω * productEstimate (fun i => F i ω) P' n) := by
        funext x
        rw [of_multiplyBy, mulVec_diagonal, mulVec_diagonal, mulVec_diagonal]
        have := (r0 n x).ne'; have := (pr n x).ne'
        simp only [F', d, prod_range_succ, Pi.mul_apply]; field_simp
      rw [simplified, ih, s, productEstimate, mulVec_mulVec, mulVec_mulVec]
      simp only [P', ← Matrix.mul_assoc, DD, Matrix.one_mul]
  refine ⟨P', fun i => ⟨?_, ?_⟩, ?_⟩
  · calc P' i * P' i = D' (i + 1) * P i * (D (i + 1) * D' (i + 1)) * P i * D (i + 1) := by simp only [P', Matrix.mul_assoc]
      _ = P' i := by rw [DD, Matrix.mul_one, Matrix.mul_assoc (D' (i + 1)), hP i]
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · have form (g : X → ℝ) : g ⬝ᵥ (vecMulVec w w *ᵥ g) = (w ⬝ᵥ g) ^ 2 := by
      simp only [dotProduct, mulVec, vecMulVec_apply, mul_sum, sum_mul, sq]
      rw [sum_comm]
      exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
    have fin (ω : Ω) : w ⬝ᵥ (run (fun i => multiplyBy (F' i ω)) u k - simplified (fun i => multiplyBy (F' i ω)) P u k) =
        mean (∏ i ∈ range k, F i ω) - mean (productEstimate (fun i => F i ω) P' k) := by
      rw [st]
      simp only [mean, dotProduct, ← sub_div, ← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun x _ => ?_
      have a := (pr k x).ne'
      have q : ∏ i ∈ range k, F' i ω x = (∏ i ∈ range k, F i ω x) / ∏ i ∈ range k, r i x := prod_div_distrib _ _
      rw [Pi.sub_apply, run_multiplyBy, q, mulVec_diagonal, Finset.prod_apply]
      simp only [w, d]
      have := uu x
      field_simp
      rw [← this]; ring
    simp only [meanError, form, fin]

/-- **A bound for each input.** If the mean square of the factors is at most `β i x` at the input `x`, the scale is the square of the mean over all inputs of the root of
`∏ β i x`. -/
public theorem exists_product_estimate_of_bounds [Nonempty X] (hm : ∀ i, Measurable (F i)) (hF : ∀ i x, MemLp (fun ω => F i ω x) 2 μ) (hi : iIndepFun F μ)
    {β : ℕ → X → ℝ} (β0 : ∀ i x, 0 < β i x) (hβ : ∀ i x, ∫ ω, F i ω x ^ 2 ∂μ ≤ β i x) (k m : ℕ) :
    ∃ P : ℕ → Matrix X X ℝ, (∀ i, P i * P i = P i ∧ (P i).rank ≤ m) ∧
      ∫ ω, (mean (∏ i ∈ range k, F i ω) - mean (productEstimate (fun i => F i ω) P k)) ^ 2 ∂μ ≤ mean (fun x => √(∏ i ∈ range k, β i x)) ^ 2 / (m + 1) := by
  obtain ⟨A, Q, u, h, hQ, sc, tr⟩ := exists_rescaled hm hF hi β0 hβ k
  obtain ⟨P, hP, e⟩ := exists_simplification_of_moment h hQ k m u
  obtain ⟨P', hP', e'⟩ := tr P fun i => (hP i).1
  refine ⟨P', fun i => ⟨(hP' i).1, (hP' i).2.trans (hP i).2⟩, ?_⟩
  rw [e']
  simpa only [prod_const_one, one_mul, sc] using e

private theorem sq_mean_root_le [Nonempty X] (hm : ∀ i, Measurable (F i)) (hF : ∀ i x, MemLp (fun ω => F i ω x) 2 μ) (hi : iIndepFun F μ)
    (pos : ∀ i x, 0 < ∫ ω, F i ω x ^ 2 ∂μ) (k : ℕ) :
    mean (fun x => √(∏ i ∈ range k, ∫ ω, F i ω x ^ 2 ∂μ)) ^ 2 ≤ ∫ ω, mean (fun x => (∏ i ∈ range k, F i ω x) ^ 2) ∂μ := by
  have ind (x : X) : iIndepFun (fun i ω => F i ω x ^ 2) μ := hi.comp (fun _ f => f x ^ 2) fun _ => by fun_prop
  have pm (x : X) (k : ℕ) : Integrable (fun ω => ∏ i ∈ range k, F i ω x ^ 2) μ ∧ ∫ ω, ∏ i ∈ range k, F i ω x ^ 2 ∂μ = ∏ i ∈ range k, ∫ ω, F i ω x ^ 2 ∂μ := by
    have me (i : ℕ) : Measurable fun ω => F i ω x ^ 2 := ((measurable_pi_apply x).comp (hm i)).pow_const 2
    induction k with
    | zero => simp
    | succ k ih =>
      have j : IndepFun (∏ i ∈ range k, fun ω => F i ω x ^ 2) (fun ω => F k ω x ^ 2) μ := (ind x).indepFun_prod_range_succ me k
      have e1 : (∏ i ∈ range k, fun ω => F i ω x ^ 2) = fun ω => ∏ i ∈ range k, F i ω x ^ 2 := by funext ω; simp
      rw [e1] at j
      simp only [prod_range_succ]
      exact ⟨j.integrable_mul ih.1 (hF k x).integrable_sq, by rw [j.integral_fun_mul_eq_mul_integral ih.1.1 (hF k x).integrable_sq.1, ih.2]⟩
  have c0 : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have r : ∫ ω, mean (fun x => (∏ i ∈ range k, F i ω x) ^ 2) ∂μ = mean fun x => ∏ i ∈ range k, ∫ ω, F i ω x ^ 2 ∂μ := by
    simp only [mean, integral_div, ← prod_pow]
    rw [integral_finsetSum _ fun x _ => (pm x k).1]
    simp only [(pm _ k).2]
  rw [r]
  have cs := _root_.sq_sum_le_card_mul_sum_sq (s := (univ : Finset X)) (f := fun x => √(∏ i ∈ range k, ∫ ω, F i ω x ^ 2 ∂μ))
  simp only [Real.sq_sqrt (prod_nonneg fun i _ => (pos i _).le), card_univ] at cs
  simp only [mean]
  rw [div_pow, div_le_div_iff₀ (by positivity) c0]
  nlinarith

/-- **As good as sampling, for every product of independent random functions.** The mean squared error with `m` directions is at most `1 / (m + 1)` times the mean of the
squared product. For sampling `m` inputs it is `1 / m` times that, less the part that comes from the answer itself. -/
public theorem exists_product_estimate_le_sampling [Nonempty X] (hm : ∀ i, Measurable (F i)) (hF : ∀ i x, MemLp (fun ω => F i ω x) 2 μ) (hi : iIndepFun F μ)
    (pos : ∀ i x, 0 < ∫ ω, F i ω x ^ 2 ∂μ) (k m : ℕ) :
    ∃ P : ℕ → Matrix X X ℝ, (∀ i, P i * P i = P i ∧ (P i).rank ≤ m) ∧
      ∫ ω, (mean (∏ i ∈ range k, F i ω) - mean (productEstimate (fun i => F i ω) P k)) ^ 2 ∂μ ≤ (∫ ω, mean (fun x => (∏ i ∈ range k, F i ω x) ^ 2) ∂μ) / (m + 1) := by
  obtain ⟨P, hP, e⟩ := exists_product_estimate_of_bounds hm hF hi pos (fun _ _ => le_rfl) k m
  refine ⟨P, hP, e.trans (div_le_div_of_nonneg_right (sq_mean_root_le hm hF hi pos k) (by positivity))⟩

/-! ### Fixed inputs do about as well

The number of directions alone does not set these projections apart from sampling: for the mean of any random function there are `m` fixed inputs that do as well as `m` random ones.
-/

/-- **`m` fixed inputs, chosen well, are as good as `m` random ones.** For any random function on any probability space, with the same inputs for each draw of the function, the mean squared
error is at most the mean square less that of the answer, divided by `m`. -/
public theorem exists_inputs {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {g : Ω → X → ℝ} (hg : Measurable (Function.uncurry g))
    (h2 : MemLp (Function.uncurry g) 2 (μ.prod π)) {m : ℕ} (hm : 0 < m) : ∃ x : Fin m → X,
      ∫ ω, (∫ y, g ω y ∂π - (∑ j, g ω (x j)) / m) ^ 2 ∂μ ≤ (∫ ω, ∫ y, g ω y ^ 2 ∂π ∂μ - ∫ ω, (∫ y, g ω y ∂π) ^ 2 ∂μ) / m := by
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have sq : Integrable (fun p : Ω × X => g p.1 p.2 ^ 2) (μ.prod π) := h2.integrable_sq
  have ae2 : ∀ᵐ ω ∂μ, MemLp (g ω) 2 π := by
    filter_upwards [sq.prod_right_ae] with ω h
    exact (memLp_two_iff_integrable_sq (hg.comp measurable_prodMk_left).aestronglyMeasurable).2 h
  let a : Ω → ℝ := fun ω => ∫ y, g ω y ∂π
  have ma : Measurable a := (hg.stronglyMeasurable.integral_prod_right).measurable
  let J : Ω → (Fin m → X) → ℝ := fun ω x => (a ω - (∑ j, g ω (x j)) / m) ^ 2
  have mJ : Measurable (Function.uncurry J) := by
    refine ((ma.comp measurable_fst).sub ((Finset.measurable_sum _ fun j _ => ?_).div_const _)).pow_const 2
    exact hg.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have key : ∀ᵐ ω ∂μ, Integrable (J ω) (Measure.pi fun _ : Fin m => π) ∧
      ∫ x, J ω x ∂(Measure.pi fun _ : Fin m => π) = (∫ y, g ω y ^ 2 ∂π - a ω ^ 2) / m := by
    filter_upwards [ae2] with ω h
    have hj (j : Fin m) : MemLp (fun x : Fin m → X => g ω (x j)) 2 (Measure.pi fun _ : Fin m => π) :=
      h.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => π) j)
    have hs : MemLp (∑ j, fun x : Fin m → X => g ω (x j)) 2 (Measure.pi fun _ : Fin m => π) := memLp_finsetSum' _ fun j _ => hj j
    have hv := variance_sum_pi (μ := fun _ : Fin m => π) (X := fun _ => g ω) fun _ => h
    have he : ∫ x, (∑ j, fun x : Fin m → X => g ω (x j)) x ∂(Measure.pi fun _ : Fin m => π) = m * a ω := by
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ fun j _ => (hj j).integrable one_le_two]
      simp only [integral_comp_eval (μ := fun _ : Fin m => π) (f := g ω) h.1]
      simp [a]
    have e (x : Fin m → X) : J ω x = ((∑ j, fun x : Fin m → X => g ω (x j)) x - m * a ω) ^ 2 / m ^ 2 := by
      simp only [J, Finset.sum_apply]; field_simp; ring
    refine ⟨?_, ?_⟩
    · simp only [funext e]
      exact ((hs.sub (memLp_const _)).integrable_sq).div_const _
    · simp only [e, integral_div]
      rw [variance_eq_integral hs.1.aemeasurable, he] at hv
      rw [hv]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, variance_eq_sub h]
      simp only [a, Pi.pow_apply]; field_simp
  have i1 : Integrable (fun ω => ∫ y, g ω y ^ 2 ∂π) μ := sq.integral_prod_left
  have i2 : Integrable (fun ω => a ω ^ 2) μ := by
    refine i1.mono' (ma.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae2] with ω h
    have := variance_nonneg (g ω) π
    rw [variance_eq_sub h] at this
    simp only [Pi.pow_apply] at this
    rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith
  have iJ : Integrable (Function.uncurry J) (μ.prod (Measure.pi fun _ : Fin m => π)) := by
    refine (integrable_prod_iff mJ.aestronglyMeasurable).2 ⟨key.mono fun ω h => h.1, ((i1.sub i2).div_const (m : ℝ)).congr ?_⟩
    filter_upwards [key] with ω h
    refine h.2.symm.trans (integral_congr_ae (.of_forall fun x => ?_))
    exact (Real.norm_of_nonneg (sq_nonneg _)).symm
  obtain ⟨x, hx⟩ := exists_le_integral (μ := Measure.pi fun _ : Fin m => π) iJ.integral_prod_right
  refine ⟨x, hx.trans (le_of_eq ?_)⟩
  refine (integral_integral_swap iJ).symm.trans ?_
  refine (integral_congr_ae (key.mono fun ω h => h.2)).trans ?_
  rw [integral_div, integral_sub i1 i2]

/-- A projection that reads the inputs with `c x ≠ 0` only, and after which the mean is the sum with the weights `c`. -/
private theorem exists_reading [Nonempty X] (c : X → ℝ) {y : X} (hy : c y = 0) {m : ℕ} (hc : (univ.filter fun x => c x ≠ 0).card ≤ m) :
    ∃ P : Matrix X X ℝ, P * P = P ∧ P.rank ≤ m ∧ (∀ g : X → ℝ, mean (P *ᵥ g) = ∑ x, c x * g x) ∧ ∀ f g : X → ℝ, P *ᵥ (f * (P *ᵥ g)) = P *ᵥ (f * g) := by
  let N : ℝ := Fintype.card X
  have N0 : N ≠ 0 := by simp [N]
  let P : Matrix X X ℝ := fun s t => if c t = 0 then 0 else if s = t then 1 else if s = y then N * c t - 1 else 0
  have on (g : X → ℝ) {s : X} (hs : c s ≠ 0) : (P *ᵥ g) s = g s := by
    have sy : s ≠ y := fun e => hs (e ▸ hy)
    rw [mulVec, dotProduct, sum_eq_single s]
    · simp [P, hs]
    · intro t _ ht; simp [P, ht.symm, sy]
    · simp
  have reads (g h : X → ℝ) (e : ∀ t, c t ≠ 0 → g t = h t) : P *ᵥ g = P *ᵥ h := by
    funext s; refine sum_congr rfl fun t _ => ?_
    by_cases ht : c t = 0
    · simp [P, ht]
    · rw [e t ht]
  refine ⟨P, ?_, ?_, fun g => ?_, fun f g => reads _ _ fun t ht => by simp [on g ht]⟩
  · refine Matrix.ext_of_mulVec_single fun t => ?_
    rw [← mulVec_mulVec]; exact reads _ _ fun s hs => on _ hs
  · have e : P = P * diagonal fun t => if c t = 0 then 0 else 1 := by
      ext s t; rw [mul_diagonal]; by_cases ht : c t = 0 <;> simp [P, ht]
    rw [e]
    refine (rank_mul_le_right _ _).trans ?_
    rw [rank_diagonal, Fintype.card_subtype]
    refine le_trans (card_le_card fun t => ?_) hc
    simp
  · have col (t : X) : ∑ s, P s t = N * c t := by
      by_cases ht : c t = 0
      · simp [P, ht]
      · have ty : t ≠ y := fun e => ht (e ▸ hy)
        rw [← add_sum_erase _ _ (mem_univ t), ← add_sum_erase _ _ (mem_erase.2 ⟨ty.symm, mem_univ y⟩), sum_eq_zero]
        · simp [P, ht, ty.symm]
        · intro s hs; simp only [mem_erase, mem_univ, and_true] at hs; simp [P, hs.1, hs.2]
    simp only [mean, mulVec, dotProduct]
    rw [sum_comm]
    simp only [← sum_mul, col]
    rw [sum_div]; refine sum_congr rfl fun t _ => ?_
    change N * c t * g t / N = _; field_simp

/-- **Fixed inputs are a case of the projections.** For products of any random functions on a finite set, independent or not, one projection of rank at most `m`, used after each step, has a mean
squared error of at most `1 / m` times the mean of the squared product less that of the squared answer. Compare `exists_product_estimate_le_sampling`. -/
public theorem exists_product_estimate_of_inputs [Nonempty X] {F : ℕ → Ω → X → ℝ} (hF : ∀ i x, Measurable fun ω => F i ω x) (k : ℕ)
    (h2 : ∀ x, MemLp (fun ω => ∏ i ∈ range k, F i ω x) 2 μ) {m : ℕ} (hm : 0 < m) : ∃ P : Matrix X X ℝ, P * P = P ∧ P.rank ≤ m ∧
      ∫ ω, (mean (∏ i ∈ range k, F i ω) - mean (productEstimate (fun i => F i ω) (fun _ => P) k)) ^ 2 ∂μ ≤
        (∫ ω, mean (fun x => (∏ i ∈ range k, F i ω x) ^ 2) ∂μ - ∫ ω, mean (∏ i ∈ range k, F i ω) ^ 2 ∂μ) / m := by
  let _ : MeasurableSpace X := ⊤
  let π : Measure X := (Fintype.card X : ENNReal)⁻¹ • Measure.count
  have : IsProbabilityMeasure π := ⟨by
    simp only [π, Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩
  have av (g : X → ℝ) : ∫ x, g x ∂π = mean g := by
    simp only [π, integral_smul_measure, integral_count, mean, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]; ring
  let g : Ω → X → ℝ := fun ω => ∏ i ∈ range k, F i ω
  have gx (ω x) : g ω x = ∏ i ∈ range k, F i ω x := Finset.prod_apply _ _ _
  have mg : Measurable (Function.uncurry g) := measurable_from_prod_countable_left fun x => by
    simp only [Function.uncurry, gx]; exact Finset.measurable_prod _ fun i _ => hF i x
  have g2 : MemLp (Function.uncurry g) 2 (μ.prod π) := by
    refine (memLp_two_iff_integrable_sq mg.aestronglyMeasurable).2 ((integrable_prod_iff' (mg.pow_const 2).aestronglyMeasurable).2 ⟨.of_forall fun x => ?_, .of_finite⟩)
    simp only [Function.uncurry, gx]; exact (h2 x).integrable_sq
  obtain ⟨x, hx⟩ := exists_inputs mg g2 hm
  simp only [av] at hx
  have e0 : (∫ ω, mean (fun x => g ω x ^ 2) ∂μ - ∫ ω, mean (g ω) ^ 2 ∂μ) / m =
      (∫ ω, mean (fun x => (∏ i ∈ range k, F i ω x) ^ 2) ∂μ - ∫ ω, mean (∏ i ∈ range k, F i ω) ^ 2 ∂μ) / m := by simp only [gx, g]
  rw [e0] at hx
  let c : X → ℝ := fun t => ((univ.filter fun j => x j = t).card : ℝ) / m
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have cs (h : X → ℝ) : ∑ t, c t * h t = (∑ j, h (x j)) / m := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := x) (fun _ _ => mem_univ _), sum_div]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_congr rfl (g := fun _ => h t) fun j hj => by rw [(mem_filter.1 hj).2]]
    simp only [c, sum_const, nsmul_eq_mul]; ring
  have cc : (univ.filter fun t => c t ≠ 0).card ≤ m := by
    refine (card_le_card (t := univ.image x) fun t ht => ?_).trans (card_image_le.trans (by simp))
    have := (mem_filter.1 ht).2
    by_contra hn
    refine this ?_
    have : (univ.filter fun j => x j = t) = ∅ := filter_eq_empty_iff.2 fun j _ e => hn (mem_image.2 ⟨j, mem_univ _, e⟩)
    simp [c, this]
  have r0 := (integral_nonneg fun ω => sq_nonneg _).trans hx
  by_cases hs : ∃ y, c y = 0
  · obtain ⟨y, hy⟩ := hs
    obtain ⟨P, h1, h2, h3, h4⟩ := exists_reading c hy cc
    refine ⟨P, h1, h2, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa [productEstimate] using r0
    · have pe (ω : Ω) (n : ℕ) : productEstimate (fun i => F i ω) (fun _ => P) (n + 1) = P *ᵥ ∏ i ∈ range (n + 1), F i ω := by
        induction n with
        | zero => simp [productEstimate]
        | succ n ih => rw [productEstimate, ih, h4, prod_range_succ _ (n + 1), mul_comm]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp only [Nat.succ_eq_add_one, pe, h3, cs]; exact hx
  · push Not at hs
    refine ⟨1, one_mul 1, ?_, ?_⟩
    · rw [rank_one]; simpa [filter_true_of_mem fun t _ => hs t] using cc
    · have pe (ω : Ω) (n : ℕ) : productEstimate (fun i => F i ω) (fun _ => 1) n = ∏ i ∈ range n, F i ω := by
        induction n with
        | zero => rfl
        | succ n ih => rw [productEstimate, ih, one_mulVec, prod_range_succ, mul_comm]
      simpa [pe] using r0

end AISafetyAtlas.Learning.StepwiseSimplification

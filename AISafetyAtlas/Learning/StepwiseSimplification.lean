module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Lagrange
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
* `exists_simplification` -- **without any symmetry it is at most `k / (m + 1)` of the scale,** for `k` steps.
* `exists_product_estimate`, `exists_product_estimate_of_shift` -- both for the mean over all inputs of a product of random functions. Many
  estimates have this form: the chance that all output neurons are active, or the share of inputs that meet all rules.

The scale is the product of bounds, one for the mean square of each factor. With shifts and exact bounds it is the mean of the squared product, and sampling `m`
inputs has a mean squared error of `1 / m` times this, less the part that comes from the answer itself. Without symmetry the scale can be much larger than the mean of the
squared product. So with symmetry this estimator, which draws no inputs, needs about as many directions as sampling needs inputs.

## Scope

* The steps are independent, and their laws are known. The error is a mean over the draw of the steps: nothing is said about one given computation.
  A trained network is not covered.
* The states are vectors of finite length. Nonlinear steps are covered only as functions that are multiplied together.
* The projections are shown to exist, from the laws alone. **How much work it takes to find and to use them is not treated.** A state is a vector with an
  entry for each input, and the theorems count the directions kept, not the time.
* `m` directions are kept at each step.
* Whether the factor `k` is needed without symmetry is left open.

## Provenance

This is the deduction-projection estimator of the Alignment Research Center. Theorem 20 of W. Wu's note "Products of symmetric random functions" (2026) is
the case with symmetry, for compact Gelfand pairs and factors with one common law. J. Hilton's note "Deductive estimation for random halfspace intersections"
(2025) has the sketch of the single simplification, and for halfspaces a bound with `k ^ 2` in place of `k` that does not use symmetry. The proofs follow
these notes. Here the spaces are finite, the factors may have different laws, and the steps may be any linear maps; the symmetry enters only as a
commutative algebra of forms. Hilton's section 7 and Wu's section 2.3 already have that the steps share one
budget, which gives the factor `k` here (`sum_loss_le`). No novelty is claimed.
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

end AISafetyAtlas.Learning.StepwiseSimplification

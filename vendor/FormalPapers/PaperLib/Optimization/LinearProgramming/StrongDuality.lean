module

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Strong Linear Programming Duality in Standard and Inequality Forms

Unconditional strong linear programming duality (without Slater conditions) for standard-form and
inequality-form linear programs over arbitrary linearly ordered fields `K`, together with
`ℝ`-valued optimal-value characterizations (`sInf` / `sSup`):

1. **Standard-form LP strong duality over linearly ordered fields**: lower-bound dual feasibility,
   primal/dual optimality transfer, zero-gap optimality characterizations, simultaneous primal and
   dual attainment from joint feasibility or primal boundedness below, and real `sInf`/`sSup`
   optimal-value equality.
2. **Inequality-form LP duality (`min {c ⬝ᵥ x | A *ᵥ x ≥ b, x ≥ 0}` and
   `max {b ⬝ᵥ y | Aᵀ *ᵥ y ≤ c, y ≥ 0}`)**: feasibility, optimality, weak duality, complementary
   slackness, slack-variable reduction to standard form, strong duality, and real `sInf`/`sSup`
   optimal-value equalities.
3. **Nontrivial `Fin 2` witnesses**: positive and negative witnesses on `Fin 2 → ℝ` for every
   inequality-form predicate and explicit coupled strong-duality witnesses.

## Main declarations

- `LinearProgramming.exists_isDualFeasible_le_dotProduct_of_forall_le`,
  `LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal`,
  `LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal`,
  `LinearProgramming.exists_isPrimalFeasible_of_isDualOptimal`,
  `LinearProgramming.exists_isPrimalOptimal_of_isDualOptimal`,
  `LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible`,
  `LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow`,
  `LinearProgramming.isPrimalOptimal_iff_exists_isDualFeasible_eq`,
  `LinearProgramming.isDualOptimal_iff_exists_isPrimalFeasible_eq`,
  `LinearProgramming.IsDualOptimal.dotProduct_eq_sSup`,
  `LinearProgramming.sInf_primalObj_eq_sSup_dualObj_of_feasible`.
- `LinearProgramming.IsIneqPrimalFeasible`, `LinearProgramming.IsIneqPrimalOptimal`,
  `LinearProgramming.IsIneqDualFeasible`, `LinearProgramming.IsIneqDualOptimal`,
  `LinearProgramming.ineq_weak_duality`, `LinearProgramming.ineq_primalObj_sub_dualObj_eq`,
  `LinearProgramming.ineq_complementary_slackness_iff`,
  `LinearProgramming.isIneqPrimalOptimal_of_complementary_slackness`,
  `LinearProgramming.isIneqDualOptimal_of_complementary_slackness`,
  `LinearProgramming.exists_isIneqDualFeasible_of_isIneqPrimalOptimal`,
  `LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal`,
  `LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`,
  `LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow`,
  `LinearProgramming.isIneqPrimalOptimal_iff_exists_isIneqDualFeasible_eq`,
  `LinearProgramming.IsIneqPrimalOptimal.dotProduct_eq_sInf`,
  `LinearProgramming.IsIneqDualOptimal.dotProduct_eq_sSup`,
  `LinearProgramming.sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible`.
-/

@[expose] public section

open scoped Matrix

namespace LinearProgramming

/-! ### Standard-form LP strong duality over linearly ordered fields -/

section StandardStrongDuality
variable {m n K : Type*} [Fintype m] [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over any linearly ordered field `K`, if a standard-form LP is primal feasible and its objective
is bounded below by `δ`, then there exists a dual feasible vector `y` with `δ ≤ b ⬝ᵥ y`. -/
theorem exists_isDualFeasible_le_dotProduct_of_forall_le
    {A : Matrix m n K} {b : m → K} {c : n → K} {δ : K}
    (hfeas : ∃ x, IsPrimalFeasible A b x)
    (hbound : ∀ x, IsPrimalFeasible A b x → δ ≤ c ⬝ᵥ x) :
    ∃ y : m → K, IsDualFeasible A c y ∧ δ ≤ b ⬝ᵥ y := by
  classical
  let M : Matrix ((m ⊕ m) ⊕ n) n K := Matrix.of fun r j ↦
    match r with
    | .inl (.inl i) => A i j
    | .inl (.inr i) => -A i j
    | .inr j' => if j' = j then (-1 : K) else 0
  let rhs : (m ⊕ m) ⊕ n → K := Sum.elim (Sum.elim b (-b)) 0
  have hM : ∀ x : n → K, M *ᵥ x ≤ rhs ↔ IsPrimalFeasible A b x := fun x ↦ by
    rw [isPrimalFeasible_iff]
    refine ⟨fun hMx ↦ ⟨funext fun i ↦ le_antisymm ?_ ?_, fun j ↦ ?_⟩, ?_⟩
    · simpa [M, rhs, Matrix.mulVec, dotProduct] using hMx (.inl (.inl i))
    · have h := hMx (.inl (.inr i))
      simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h
      exact neg_le_neg_iff.mp h
    · simpa [M, rhs, Matrix.mulVec, dotProduct] using hMx (.inr j)
    · rintro ⟨hAx, hx0⟩ ((i | i) | j)
      · simpa [M, rhs, Matrix.mulVec, dotProduct] using (congrFun hAx i).le
      · simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
          Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
        exact neg_le_neg_iff.mpr (congrFun hAx i).ge
      · simpa [M, rhs, Matrix.mulVec, dotProduct] using hx0 j
  have hne : ∃ x : n → K, M *ᵥ x ≤ rhs := by
    obtain ⟨x, hx⟩ := hfeas; exact ⟨x, (hM x).mpr hx⟩
  have hval : ∀ x : n → K, M *ᵥ x ≤ rhs → (-c) ⬝ᵥ x ≤ -δ := fun x hx ↦ by
    rw [neg_dotProduct]; exact neg_le_neg (hbound x ((hM x).mp hx))
  obtain ⟨u, hu0, hMu, hurhs⟩ := (M.farkas_affine hne (-c) (-δ)).mp hval
  let y : m → K := fun i ↦ u (.inl (.inr i)) - u (.inl (.inl i))
  refine ⟨y, fun j ↦ ?_, ?_⟩
  · have hj := congrFun hMu j
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, neg_mul, Pi.neg_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib] at hj
    have hAy : (Aᵀ *ᵥ y) j =
        (∑ i : m, A i j * u (.inl (.inr i))) - ∑ i : m, A i j * u (.inl (.inl i)) := by
      simp [y, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    have hs : 0 ≤ u (.inr j) := hu0 (.inr j)
    linarith
  · simp only [rhs, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Pi.zero_apply, mul_neg, mul_zero, Finset.sum_const_zero, add_zero,
      Finset.sum_neg_distrib] at hurhs
    have hby : b ⬝ᵥ y =
        (∑ i : m, u (.inl (.inr i)) * b i) - ∑ i : m, u (.inl (.inl i)) * b i := by
      simp [y, dotProduct, mul_sub, Finset.sum_sub_distrib, mul_comm]
    linarith

/-- **Standard-form LP strong duality (primal optimal to dual feasible)**: over any linearly ordered
field `K`, every primal optimal `x` admits a dual feasible `y` with `b ⬝ᵥ y = c ⬝ᵥ x`. -/
theorem exists_isDualFeasible_of_isPrimalOptimal {A : Matrix m n K} {b : m → K} {c x : n → K}
    (hx : IsPrimalOptimal A b c x) :
    ∃ y : m → K, IsDualFeasible A c y ∧ b ⬝ᵥ y = c ⬝ᵥ x := by
  obtain ⟨y, hy, hle⟩ :=
    exists_isDualFeasible_le_dotProduct_of_forall_le ⟨x, hx.isPrimalFeasible⟩
      fun _ hx' ↦ hx.le_dotProduct hx'
  exact ⟨y, hy, le_antisymm (weak_duality hx.isPrimalFeasible hy) hle⟩

/-- **Standard-form LP strong duality (primal optimal to dual optimal)**: over any linearly ordered
field `K`, every primal optimal `x` admits a dual optimal `y` with `b ⬝ᵥ y = c ⬝ᵥ x`. -/
theorem exists_isDualOptimal_of_isPrimalOptimal {A : Matrix m n K} {b : m → K} {c x : n → K}
    (hx : IsPrimalOptimal A b c x) :
    ∃ y : m → K, IsDualOptimal A b c y ∧ b ⬝ᵥ y = c ⬝ᵥ x := by
  obtain ⟨y, hy, hEq⟩ := exists_isDualFeasible_of_isPrimalOptimal hx
  exact ⟨y, ⟨hy, fun _ hy' ↦ (weak_duality hx.isPrimalFeasible hy').trans_eq hEq.symm⟩, hEq⟩

/-- **Standard-form LP strong duality (dual optimal to primal feasible)**: over any linearly ordered
field `K`, every dual optimal `y` admits a primal feasible `x` with `c ⬝ᵥ x = b ⬝ᵥ y`. -/
theorem exists_isPrimalFeasible_of_isDualOptimal {A : Matrix m n K} {b : m → K} {c : n → K}
    {y : m → K} (hy : IsDualOptimal A b c y) :
    ∃ x : n → K, IsPrimalFeasible A b x ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  obtain ⟨x, hx0, hAx, hxc⟩ :=
    (Aᵀ.farkas_affine ⟨y, hy.isDualFeasible⟩ b (b ⬝ᵥ y)).mp fun _ hy' ↦ hy.dotProduct_le hy'
  rw [Matrix.transpose_transpose] at hAx
  have hfeas : IsPrimalFeasible A b x := ⟨hAx, hx0⟩
  exact ⟨x, hfeas,
    le_antisymm (by rwa [dotProduct_comm]) (weak_duality hfeas hy.isDualFeasible)⟩

/-- **Standard-form LP strong duality (dual optimal to primal optimal)**: over any linearly ordered
field `K`, every dual optimal `y` admits a primal optimal `x` with `c ⬝ᵥ x = b ⬝ᵥ y`. -/
theorem exists_isPrimalOptimal_of_isDualOptimal {A : Matrix m n K} {b : m → K} {c : n → K}
    {y : m → K} (hy : IsDualOptimal A b c y) :
    ∃ x : n → K, IsPrimalOptimal A b c x ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  obtain ⟨x, hx, hEq⟩ := exists_isPrimalFeasible_of_isDualOptimal hy
  exact ⟨x, ⟨hx, fun _ hx' ↦ hEq.trans_le (weak_duality hx' hy.isDualFeasible)⟩, hEq⟩

/-- **Zero-gap optimality characterization (primal)**: over any linearly ordered field `K`, `x` is
primal optimal iff `x` is primal feasible and matches some dual feasible objective value. -/
theorem isPrimalOptimal_iff_exists_isDualFeasible_eq {A : Matrix m n K} {b : m → K}
    {c x : n → K} :
    IsPrimalOptimal A b c x ↔
      IsPrimalFeasible A b x ∧ ∃ y : m → K, IsDualFeasible A c y ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx, y, hy, hEq⟩ ↦
    ⟨hx, fun _ hx' ↦ hEq.trans_le (weak_duality hx' hy)⟩⟩
  obtain ⟨y, hy, hEq⟩ := exists_isDualFeasible_of_isPrimalOptimal hx
  exact ⟨hx.isPrimalFeasible, y, hy, hEq.symm⟩

/-- **Zero-gap optimality characterization (dual)**: over any linearly ordered field `K`, `y` is
dual optimal iff `y` is dual feasible and matches some primal feasible objective value. -/
theorem isDualOptimal_iff_exists_isPrimalFeasible_eq {A : Matrix m n K} {b : m → K} {c : n → K}
    {y : m → K} :
    IsDualOptimal A b c y ↔
      IsDualFeasible A c y ∧ ∃ x : n → K, IsPrimalFeasible A b x ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  refine ⟨fun hy ↦ ?_, fun ⟨hy, x, hx, hEq⟩ ↦
    ⟨hy, fun _ hy' ↦ (weak_duality hx hy').trans_eq hEq⟩⟩
  obtain ⟨x, hx, hEq⟩ := exists_isPrimalFeasible_of_isDualOptimal hy
  exact ⟨hy.isDualFeasible, x, hx, hEq⟩

/-- **Unconditional strong LP duality from primal and dual feasibility**: over any linearly ordered
field `K`, whenever a standard-form LP is both primal feasible and dual feasible, there exist
primal optimal `x` and dual optimal `y` attaining equal objective values `c ⬝ᵥ x = b ⬝ᵥ y`. -/
theorem exists_isPrimalOptimal_and_isDualOptimal_of_feasible
    {A : Matrix m n K} {b : m → K} {c : n → K}
    (hP : ∃ x, IsPrimalFeasible A b x) (hD : ∃ y, IsDualFeasible A c y) :
    ∃ x y, IsPrimalOptimal A b c x ∧ IsDualOptimal A b c y ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  classical
  let D : Matrix (n ⊕ (m ⊕ m) ⊕ n ⊕ Unit) (n ⊕ m) K := Matrix.of fun r col ↦
    match r, col with
    | .inl j, .inl j' => if j = j' then (-1 : K) else 0
    | .inl _, .inr _ => 0
    | .inr (.inl (.inl i)), .inl j' => A i j'
    | .inr (.inl (.inl _)), .inr _ => 0
    | .inr (.inl (.inr i)), .inl j' => -A i j'
    | .inr (.inl (.inr _)), .inr _ => 0
    | .inr (.inr (.inl _)), .inl _ => 0
    | .inr (.inr (.inl j)), .inr i' => A i' j
    | .inr (.inr (.inr ())), .inl j' => c j'
    | .inr (.inr (.inr ())), .inr i' => -b i'
  let d : n ⊕ (m ⊕ m) ⊕ n ⊕ Unit → K :=
    Sum.elim 0 (Sum.elim (Sum.elim b (-b)) (Sum.elim c 0))
  have hsol : ∃ z : n ⊕ m → K, D *ᵥ z ≤ d := by
    rw [D.exists_mulVec_le_iff_not_exists_dual d]
    rintro ⟨w, hw0, hDw, hwd⟩
    let s : n → K := fun j ↦ w (.inl j)
    let u : m → K := fun i ↦ w (.inr (.inl (.inl i))) - w (.inr (.inl (.inr i)))
    let v : n → K := fun j ↦ w (.inr (.inr (.inl j)))
    let t : K := w (.inr (.inr (.inr ())))
    have hAu_eq : ∀ j : n, (Aᵀ *ᵥ u) j + t * c j = s j := fun j ↦ by
      have hj := congrFun hDw (.inl j)
      simp only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Pi.zero_apply, ite_mul, neg_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero,
        zero_add, Finset.sum_neg_distrib] at hj
      have hAu : (Aᵀ *ᵥ u) j = (∑ i : m, A i j * w (.inr (.inl (.inl i)))) -
          ∑ i : m, A i j * w (.inr (.inl (.inr i))) := by
        simp [u, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      have htc : t * c j = c j * w (.inr (.inr (.inr ()))) := mul_comm _ _
      linarith
    have hAv_eq : A *ᵥ v = t • b := funext fun i ↦ by
      have hi := congrFun hDw (.inr i)
      simp only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Pi.zero_apply, zero_mul, neg_mul,
        Finset.sum_const_zero, zero_add] at hi
      have hAv : (A *ᵥ v) i = ∑ j : n, A i j * w (.inr (.inr (.inl j))) := rfl
      have htb : (t • b) i = b i * w (.inr (.inr (.inr ()))) := mul_comm _ _
      linarith
    have hwd_eq : w ⬝ᵥ d = b ⬝ᵥ u + c ⬝ᵥ v := by
      simp only [d, u, v, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, Pi.neg_apply, mul_zero, mul_neg, Finset.sum_const_zero, zero_add, add_zero,
        Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
      have hb1 : ∑ i : m, w (.inr (.inl (.inl i))) * b i =
          ∑ i : m, b i * w (.inr (.inl (.inl i))) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hb2 : ∑ i : m, w (.inr (.inl (.inr i))) * b i =
          ∑ i : m, b i * w (.inr (.inl (.inr i))) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hc1 : ∑ j : n, w (.inr (.inr (.inl j))) * c j =
          ∑ j : n, c j * w (.inr (.inr (.inl j))) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    rw [hwd_eq] at hwd
    have ht_nonneg : 0 ≤ t := hw0 (.inr (.inr (.inr ())))
    rcases ht_nonneg.eq_or_lt with ht0 | ht_pos
    · obtain ⟨x₀, hx₀⟩ := hP; obtain ⟨y₀, hy₀⟩ := hD
      have hbu : 0 ≤ b ⬝ᵥ u := by
        rw [← hx₀.mulVec_eq, dotProduct_comm (A *ᵥ x₀) u, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
        refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (hx₀.nonneg j)
        have hj := hAu_eq j; rw [← ht0, zero_mul, add_zero] at hj; exact hj ▸ hw0 (.inl j)
      have hcv : 0 ≤ c ⬝ᵥ v := by
        have h1 : (Aᵀ *ᵥ y₀) ⬝ᵥ v ≤ c ⬝ᵥ v := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hy₀.le j) (hw0 (.inr (.inr (.inl j))))
        have h2 : (Aᵀ *ᵥ y₀) ⬝ᵥ v = 0 := by
          rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hAv_eq, ← ht0, zero_smul,
            dotProduct_zero]
        linarith
      linarith
    · have ht_inv : 0 ≤ t⁻¹ := inv_nonneg.mpr ht_pos.le
      have hx' : IsPrimalFeasible A b (t⁻¹ • v) :=
        ⟨by rw [Matrix.mulVec_smul, hAv_eq, inv_smul_smul₀ ht_pos.ne'],
          fun j ↦ mul_nonneg ht_inv (hw0 (.inr (.inr (.inl j))))⟩
      have hy' : IsDualFeasible A c (t⁻¹ • (-u)) := fun j ↦ by
        rw [Matrix.mulVec_smul, Matrix.mulVec_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        have hsj : 0 ≤ s j := hw0 (.inl j)
        have hj : -(Aᵀ *ᵥ u) j ≤ t * c j := by linarith [hAu_eq j]
        calc t⁻¹ * -(Aᵀ *ᵥ u) j ≤ t⁻¹ * (t * c j) := mul_le_mul_of_nonneg_left hj ht_inv
          _ = c j := inv_mul_cancel_left₀ ht_pos.ne' (c j)
      have hwd' := weak_duality hx' hy'
      rw [dotProduct_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hwd'
      have hmul := mul_le_mul_of_nonneg_left hwd' ht_pos.le
      rw [mul_inv_cancel_left₀ ht_pos.ne', mul_inv_cancel_left₀ ht_pos.ne'] at hmul
      linarith
  obtain ⟨z, hz⟩ := hsol
  let x : n → K := fun j ↦ z (.inl j); let y : m → K := fun i ↦ z (.inr i)
  have hx : IsPrimalFeasible A b x := by
    refine ⟨funext fun i ↦ le_antisymm ?_ ?_, fun j ↦ ?_⟩
    · simpa [D, d, x, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        hz (.inr (.inl (.inl i)))
    · have h := hz (.inr (.inl (.inr i)))
      simp only [D, d, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul, zero_mul, Finset.sum_const_zero,
        add_zero, Finset.sum_neg_distrib] at h
      exact neg_le_neg_iff.mp h
    · simpa [D, d, x, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hz (.inl j)
  have hy : IsDualFeasible A c y := fun j ↦ by
    simpa [D, d, y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hz (.inr (.inr (.inl j)))
  have hle : c ⬝ᵥ x ≤ b ⬝ᵥ y := by
    have h := hz (.inr (.inr (.inr ())))
    simp only [D, d, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
      Sum.elim_inr, Pi.zero_apply, neg_mul, Finset.sum_neg_distrib] at h
    exact sub_nonpos.mp (by simpa [x, y, dotProduct, sub_eq_add_neg] using h)
  have hEq : c ⬝ᵥ x = b ⬝ᵥ y := le_antisymm hle (weak_duality hx hy)
  exact ⟨x, y, ⟨hx, fun _ hx' ↦ hEq.trans_le (weak_duality hx' hy)⟩,
    ⟨hy, fun _ hy' ↦ (weak_duality hx hy').trans_eq hEq⟩, hEq⟩

/-- **Unconditional strong LP duality from primal feasibility and boundedness below**: over any
linearly ordered field `K`, if a standard-form LP is primal feasible and its primal objective image
is bounded below, then both primal and dual attain optimality with `c ⬝ᵥ x = b ⬝ᵥ y`. -/
theorem exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow
    {A : Matrix m n K} {b : m → K} {c : n → K} (hfeas : ∃ x, IsPrimalFeasible A b x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | IsPrimalFeasible A b x})) :
    ∃ x y, IsPrimalOptimal A b c x ∧ IsDualOptimal A b c y ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  obtain ⟨δ, hδ⟩ := hbdd
  obtain ⟨y₀, hy₀, -⟩ :=
    exists_isDualFeasible_le_dotProduct_of_forall_le hfeas fun x hx ↦ hδ ⟨x, hx, rfl⟩
  exact exists_isPrimalOptimal_and_isDualOptimal_of_feasible hfeas ⟨y₀, hy₀⟩

end StandardStrongDuality

section StandardRealSup
variable {m n : Type*} [Fintype m]

/-- The objective value of any dual optimal solution of a standard-form LP over `ℝ` equals the
supremum of the dual objective image. -/
theorem IsDualOptimal.dotProduct_eq_sSup {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {y : m → ℝ} (hy : IsDualOptimal A b c y) :
    b ⬝ᵥ y = sSup ((b ⬝ᵥ ·) '' {y' : m → ℝ | IsDualFeasible A c y'}) :=
  (show IsGreatest ((b ⬝ᵥ ·) '' {y' : m → ℝ | IsDualFeasible A c y'}) (b ⬝ᵥ y) from
    ⟨⟨y, hy.isDualFeasible, rfl⟩,
      by rintro _ ⟨y', hy', rfl⟩; exact hy.dotProduct_le hy'⟩).csSup_eq.symm

/-- The objective value of any primal optimal solution of a standard-form LP over `ℝ` equals the
infimum of the primal objective image. -/
theorem IsPrimalOptimal.dotProduct_eq_sInf {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c x : n → ℝ} (hx : IsPrimalOptimal A b c x) :
    c ⬝ᵥ x = sInf ((c ⬝ᵥ ·) '' {y : n → ℝ | IsPrimalFeasible A b y}) := by
  have hleast : IsLeast ((c ⬝ᵥ ·) '' {y : n → ℝ | IsPrimalFeasible A b y}) (c ⬝ᵥ x) :=
    ⟨⟨x, hx.isPrimalFeasible, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hx.le_dotProduct hy⟩
  exact hleast.csInf_eq.symm

/-- For a standard-form LP over `ℝ` that is both primal and dual feasible, the infimal primal
objective value equals the supremal dual objective value. -/
theorem sInf_primalObj_eq_sSup_dualObj_of_feasible [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hP : ∃ x, IsPrimalFeasible A b x) (hD : ∃ y, IsDualFeasible A c y) :
    sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | IsPrimalFeasible A b x}) =
      sSup ((b ⬝ᵥ ·) '' {y : m → ℝ | IsDualFeasible A c y}) := by
  obtain ⟨x, y, hx, hy, hEq⟩ := exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP hD
  rw [← hx.dotProduct_eq_sInf, ← hy.dotProduct_eq_sSup, hEq]

end StandardRealSup

/-! ### Inequality-form LP definitions, weak duality, and strong duality -/

section IneqPrimalDefs
variable {m n R : Type*} [Fintype n] [CommSemiring R] [PartialOrder R]

/-- Primal feasibility for an inequality-form LP: `b i ≤ (A *ᵥ x) i` and `0 ≤ x j`. -/
def IsIneqPrimalFeasible (A : Matrix m n R) (b : m → R) (x : n → R) : Prop :=
  (∀ i, b i ≤ (A *ᵥ x) i) ∧ ∀ j, 0 ≤ x j

lemma isIneqPrimalFeasible_def (A : Matrix m n R) (b : m → R) (x : n → R) :
    IsIneqPrimalFeasible A b x = ((∀ i, b i ≤ (A *ᵥ x) i) ∧ ∀ j, 0 ≤ x j) := rfl

variable {A : Matrix m n R} {b : m → R} {c x x' : n → R}

@[simp, grind =] lemma isIneqPrimalFeasible_iff :
    IsIneqPrimalFeasible A b x ↔ (∀ i, b i ≤ (A *ᵥ x) i) ∧ ∀ j, 0 ≤ x j := .rfl

/-- An inequality-form primal feasible vector satisfies `b i ≤ (A *ᵥ x) i` for every `i`. -/
theorem IsIneqPrimalFeasible.le_mulVec (hx : IsIneqPrimalFeasible A b x) (i : m) :
    b i ≤ (A *ᵥ x) i := hx.1 i

/-- Every coordinate of an inequality-form primal feasible vector is nonnegative. -/
theorem IsIneqPrimalFeasible.nonneg (hx : IsIneqPrimalFeasible A b x) (j : n) : 0 ≤ x j := hx.2 j

/-- Primal optimality for an inequality-form LP: `x` is primal feasible and minimizes `c ⬝ᵥ x`.
-/
def IsIneqPrimalOptimal (A : Matrix m n R) (b : m → R) (c : n → R) (x : n → R) : Prop :=
  IsIneqPrimalFeasible A b x ∧ ∀ x', IsIneqPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x'

lemma isIneqPrimalOptimal_def (A : Matrix m n R) (b : m → R) (c : n → R) (x : n → R) :
    IsIneqPrimalOptimal A b c x =
      (IsIneqPrimalFeasible A b x ∧
        ∀ x', IsIneqPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x') := rfl

@[simp, grind =] lemma isIneqPrimalOptimal_iff :
    IsIneqPrimalOptimal A b c x ↔
      IsIneqPrimalFeasible A b x ∧
        ∀ x', IsIneqPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x' := .rfl

/-- An inequality-form primal optimal vector is primal feasible. -/
theorem IsIneqPrimalOptimal.isIneqPrimalFeasible (hx : IsIneqPrimalOptimal A b c x) :
    IsIneqPrimalFeasible A b x := hx.1

/-- An inequality-form primal optimal vector minimizes `c ⬝ᵥ x` over all feasible vectors. -/
theorem IsIneqPrimalOptimal.le_dotProduct (hx : IsIneqPrimalOptimal A b c x)
    (hx' : IsIneqPrimalFeasible A b x') : c ⬝ᵥ x ≤ c ⬝ᵥ x' := hx.2 x' hx'

end IneqPrimalDefs

section IneqDualDefs
variable {m n R : Type*} [Fintype m] [CommSemiring R] [PartialOrder R]

/-- Dual feasibility for an inequality-form LP: `(Aᵀ *ᵥ y) j ≤ c j` and `0 ≤ y i`. -/
def IsIneqDualFeasible (A : Matrix m n R) (c : n → R) (y : m → R) : Prop :=
  (∀ j, (Aᵀ *ᵥ y) j ≤ c j) ∧ ∀ i, 0 ≤ y i

lemma isIneqDualFeasible_def (A : Matrix m n R) (c : n → R) (y : m → R) :
    IsIneqDualFeasible A c y = ((∀ j, (Aᵀ *ᵥ y) j ≤ c j) ∧ ∀ i, 0 ≤ y i) := rfl

variable {A : Matrix m n R} {b y y' : m → R} {c : n → R}

@[simp, grind =] lemma isIneqDualFeasible_iff :
    IsIneqDualFeasible A c y ↔ (∀ j, (Aᵀ *ᵥ y) j ≤ c j) ∧ ∀ i, 0 ≤ y i := .rfl

/-- Coordinatewise dual inequality for an inequality-form dual feasible vector. -/
theorem IsIneqDualFeasible.le (hy : IsIneqDualFeasible A c y) (j : n) : (Aᵀ *ᵥ y) j ≤ c j :=
  hy.1 j

/-- Every coordinate of an inequality-form dual feasible vector is nonnegative. -/
theorem IsIneqDualFeasible.nonneg (hy : IsIneqDualFeasible A c y) (i : m) : 0 ≤ y i := hy.2 i

/-- Inequality-form dual feasibility implies standard-form dual feasibility. -/
theorem IsIneqDualFeasible.to_isDualFeasible (hy : IsIneqDualFeasible A c y) :
    IsDualFeasible A c y := hy.1

/-- Dual optimality for an inequality-form LP: `y` is dual feasible and maximizes `b ⬝ᵥ y`. -/
def IsIneqDualOptimal (A : Matrix m n R) (b : m → R) (c : n → R) (y : m → R) : Prop :=
  IsIneqDualFeasible A c y ∧ ∀ y', IsIneqDualFeasible A c y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y

lemma isIneqDualOptimal_def (A : Matrix m n R) (b : m → R) (c : n → R) (y : m → R) :
    IsIneqDualOptimal A b c y =
      (IsIneqDualFeasible A c y ∧
        ∀ y', IsIneqDualFeasible A c y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y) := rfl

@[simp, grind =] lemma isIneqDualOptimal_iff :
    IsIneqDualOptimal A b c y ↔
      IsIneqDualFeasible A c y ∧
        ∀ y', IsIneqDualFeasible A c y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y := .rfl

/-- An inequality-form dual optimal vector is dual feasible. -/
theorem IsIneqDualOptimal.isIneqDualFeasible (hy : IsIneqDualOptimal A b c y) :
    IsIneqDualFeasible A c y := hy.1

/-- An inequality-form dual optimal vector maximizes `b ⬝ᵥ y` over all dual feasible vectors. -/
theorem IsIneqDualOptimal.dotProduct_le (hy : IsIneqDualOptimal A b c y)
    (hy' : IsIneqDualFeasible A c y') : b ⬝ᵥ y' ≤ b ⬝ᵥ y := hy.2 y' hy'

end IneqDualDefs

section IneqWeakDuality
variable {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R] [PartialOrder R]
  [IsOrderedRing R]

/-- **Inequality-form weak LP duality** over an ordered commutative semiring: for any
inequality-form primal feasible `x` and dual feasible `y`, `b ⬝ᵥ y ≤ c ⬝ᵥ x`. -/
theorem ineq_weak_duality {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}
    (hx : IsIneqPrimalFeasible A b x) (hy : IsIneqDualFeasible A c y) :
    b ⬝ᵥ y ≤ c ⬝ᵥ x := by
  have h1 : b ⬝ᵥ y ≤ (A *ᵥ x) ⬝ᵥ y :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hx.le_mulVec i) (hy.nonneg i)
  have h2 : (A *ᵥ x) ⬝ᵥ y = (Aᵀ *ᵥ y) ⬝ᵥ x := by
    rw [dotProduct_comm (A *ᵥ x) y, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h3 : (Aᵀ *ᵥ y) ⬝ᵥ x ≤ c ⬝ᵥ x :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hy.le j) (hx.nonneg j)
  exact h1.trans (h2.trans_le h3)

end IneqWeakDuality

section IneqComplementarySlackness
variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]

/-- Exact inequality-form LP duality gap identity: for any `x` and `y`,
`c ⬝ᵥ x - b ⬝ᵥ y = dualSlack A c y ⬝ᵥ x + (A *ᵥ x - b) ⬝ᵥ y`. -/
theorem ineq_primalObj_sub_dualObj_eq (A : Matrix m n R) (b : m → R) (c x : n → R)
    (y : m → R) : c ⬝ᵥ x - b ⬝ᵥ y = dualSlack A c y ⬝ᵥ x + (A *ᵥ x - b) ⬝ᵥ y := by
  have hswap : (Aᵀ *ᵥ y) ⬝ᵥ x = (A *ᵥ x) ⬝ᵥ y := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [dualSlack_def, sub_dotProduct, sub_dotProduct, hswap]; ring

variable [PartialOrder R] [IsOrderedRing R]
  {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}

/-- **Inequality-form complementary slackness characterization**: for inequality-form primal
feasible `x` and dual feasible `y`, `c ⬝ᵥ x = b ⬝ᵥ y` iff `dualSlack A c y j * x j = 0` for all
`j` and `((A *ᵥ x) i - b i) * y i = 0` for all `i`. -/
theorem ineq_complementary_slackness_iff (hx : IsIneqPrimalFeasible A b x)
    (hy : IsIneqDualFeasible A c y) :
    c ⬝ᵥ x = b ⬝ᵥ y ↔
      (∀ j, dualSlack A c y j * x j = 0) ∧ ∀ i, ((A *ᵥ x) i - b i) * y i = 0 := by
  have h1 : 0 ≤ dualSlack A c y ⬝ᵥ x :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy.to_isDualFeasible.dualSlack_nonneg j) (hx.nonneg j)
  have h2 : 0 ≤ (A *ᵥ x - b) ⬝ᵥ y :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hx.le_mulVec i)) (hy.nonneg i)
  rw [← sub_eq_zero, ineq_primalObj_sub_dualObj_eq, add_eq_zero_iff_of_nonneg h1 h2, dotProduct,
    dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hy.to_isDualFeasible.dualSlack_nonneg j) (hx.nonneg j),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (show 0 ≤ (A *ᵥ x - b) i from sub_nonneg.mpr (hx.le_mulVec i)) (hy.nonneg i)]
  simp

/-- Complementary slackness certifies inequality-form primal optimality. -/
theorem isIneqPrimalOptimal_of_complementary_slackness (hx : IsIneqPrimalFeasible A b x)
    (hy : IsIneqDualFeasible A c y) (hcs : ∀ j, dualSlack A c y j * x j = 0)
    (hcs' : ∀ i, ((A *ᵥ x) i - b i) * y i = 0) : IsIneqPrimalOptimal A b c x :=
  ⟨hx, fun _ hx' ↦
    ((ineq_complementary_slackness_iff hx hy).mpr ⟨hcs, hcs'⟩).trans_le
      (ineq_weak_duality hx' hy)⟩

/-- Complementary slackness certifies inequality-form dual optimality. -/
theorem isIneqDualOptimal_of_complementary_slackness (hx : IsIneqPrimalFeasible A b x)
    (hy : IsIneqDualFeasible A c y) (hcs : ∀ j, dualSlack A c y j * x j = 0)
    (hcs' : ∀ i, ((A *ᵥ x) i - b i) * y i = 0) : IsIneqDualOptimal A b c y :=
  ⟨hy, fun _ hy' ↦
    (ineq_weak_duality hx hy').trans_eq
      ((ineq_complementary_slackness_iff hx hy).mpr ⟨hcs, hcs'⟩)⟩

end IneqComplementarySlackness

section IneqStrongDuality
variable {m n K : Type*}

private noncomputable def slackMatrix [Ring K] (A : Matrix m n K) : Matrix m (n ⊕ m) K :=
  let _ := Classical.decEq m
  Matrix.of fun i k ↦ match k with | .inl j => A i j | .inr i' => if i = i' then (-1 : K) else 0

private def slackCost [Zero K] (c : n → K) : n ⊕ m → K := Sum.elim c 0

private lemma slackMatrix_mulVec [Fintype m] [Fintype n] [CommRing K]
    (A : Matrix m n K) (z : n ⊕ m → K) (i : m) :
    (slackMatrix A *ᵥ z) i = (A *ᵥ fun j ↦ z (.inl j)) i - z (.inr i) := by
  classical
  simp [slackMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

private lemma slackCost_dotProduct [Fintype m] [Fintype n] [CommSemiring K]
    (c : n → K) (z : n ⊕ m → K) :
    slackCost (m := m) c ⬝ᵥ z = c ⬝ᵥ fun j ↦ z (.inl j) := by
  simp [slackCost, dotProduct, Fintype.sum_sum_type]

variable [Fintype m] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma isDualFeasible_slack_iff {A : Matrix m n K} {c : n → K} {y : m → K} :
    IsDualFeasible (slackMatrix A) (slackCost c) y ↔ IsIneqDualFeasible A c y := by
  classical
  rw [isDualFeasible_iff, isIneqDualFeasible_iff, Sum.forall]
  refine and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun i ↦ ?_) <;>
    simp [slackMatrix, slackCost, Matrix.mulVec, dotProduct]

private lemma isDualOptimal_slack_iff {A : Matrix m n K} {b : m → K} {c : n → K} {y : m → K} :
    IsDualOptimal (slackMatrix A) b (slackCost c) y ↔ IsIneqDualOptimal A b c y := by
  simp only [isDualOptimal_iff, isIneqDualOptimal_iff, isDualFeasible_slack_iff]

variable [Fintype n]

private lemma isPrimalFeasible_slack_of_ineq {A : Matrix m n K} {b : m → K} {x : n → K}
    (hx : IsIneqPrimalFeasible A b x) :
    IsPrimalFeasible (slackMatrix A) b (Sum.elim x (A *ᵥ x - b)) :=
  ⟨funext fun i ↦ by rw [slackMatrix_mulVec]; simp,
    Sum.rec hx.nonneg fun i ↦ sub_nonneg.mpr (hx.le_mulVec i)⟩

private lemma isIneqPrimalFeasible_of_slack {A : Matrix m n K} {b : m → K} {z : n ⊕ m → K}
    (hz : IsPrimalFeasible (slackMatrix A) b z) : IsIneqPrimalFeasible A b (fun j ↦ z (.inl j)) :=
  ⟨fun i ↦ by
      have hi := congrFun hz.mulVec_eq i
      rw [slackMatrix_mulVec] at hi
      linarith [hz.nonneg (.inr i)],
    fun j ↦ hz.nonneg (.inl j)⟩

private lemma isIneqPrimalOptimal_of_slack {A : Matrix m n K} {b : m → K} {c : n → K}
    {z : n ⊕ m → K} (hz : IsPrimalOptimal (slackMatrix A) b (slackCost c) z) :
    IsIneqPrimalOptimal A b c (fun j ↦ z (.inl j)) :=
  ⟨isIneqPrimalFeasible_of_slack hz.isPrimalFeasible, fun x' hx' ↦ by
    have hle := hz.le_dotProduct (isPrimalFeasible_slack_of_ineq hx')
    rw [slackCost_dotProduct, slackCost_dotProduct] at hle; simpa using hle⟩

/-- **Inequality-form LP strong duality (primal optimal to dual feasible)**: over any linearly
ordered field `K`, every inequality-form primal optimal `x` admits an inequality-form dual
feasible `y` with `b ⬝ᵥ y = c ⬝ᵥ x`. -/
theorem exists_isIneqDualFeasible_of_isIneqPrimalOptimal {A : Matrix m n K} {b : m → K}
    {c x : n → K} (hx : IsIneqPrimalOptimal A b c x) :
    ∃ y : m → K, IsIneqDualFeasible A c y ∧ b ⬝ᵥ y = c ⬝ᵥ x := by
  have hx' : IsPrimalOptimal (slackMatrix A) b (slackCost c) (Sum.elim x (A *ᵥ x - b)) :=
    ⟨isPrimalFeasible_slack_of_ineq hx.isIneqPrimalFeasible, fun z hz ↦ by
      rw [slackCost_dotProduct, slackCost_dotProduct]
      exact hx.le_dotProduct (isIneqPrimalFeasible_of_slack hz)⟩
  obtain ⟨y, hy, hEq⟩ := exists_isDualFeasible_of_isPrimalOptimal hx'
  rw [slackCost_dotProduct] at hEq
  exact ⟨y, isDualFeasible_slack_iff.mp hy, hEq⟩

/-- **Inequality-form LP strong duality (primal optimal to dual optimal)**: over any linearly
ordered field `K`, every inequality-form primal optimal `x` admits an inequality-form dual
optimal `y` with `b ⬝ᵥ y = c ⬝ᵥ x`. -/
theorem exists_isIneqDualOptimal_of_isIneqPrimalOptimal {A : Matrix m n K} {b : m → K}
    {c x : n → K} (hx : IsIneqPrimalOptimal A b c x) :
    ∃ y : m → K, IsIneqDualOptimal A b c y ∧ b ⬝ᵥ y = c ⬝ᵥ x := by
  obtain ⟨y, hy, hEq⟩ := exists_isIneqDualFeasible_of_isIneqPrimalOptimal hx
  exact ⟨y, ⟨hy, fun _ hy' ↦
    (ineq_weak_duality hx.isIneqPrimalFeasible hy').trans_eq hEq.symm⟩, hEq⟩

/-- **Zero-gap optimality characterization (inequality-form primal)**: over any linearly ordered
field `K`, `x` is inequality-form primal optimal iff `x` is primal feasible and matches some
inequality-form dual feasible objective value. -/
theorem isIneqPrimalOptimal_iff_exists_isIneqDualFeasible_eq {A : Matrix m n K} {b : m → K}
    {c x : n → K} :
    IsIneqPrimalOptimal A b c x ↔
      IsIneqPrimalFeasible A b x ∧
        ∃ y : m → K, IsIneqDualFeasible A c y ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx, y, hy, hEq⟩ ↦
    ⟨hx, fun _ hx' ↦ hEq.trans_le (ineq_weak_duality hx' hy)⟩⟩
  obtain ⟨y, hy, hEq⟩ := exists_isIneqDualFeasible_of_isIneqPrimalOptimal hx
  exact ⟨hx.isIneqPrimalFeasible, y, hy, hEq.symm⟩

/-- **Unconditional inequality-form strong LP duality from primal and dual feasibility**: over any
linearly ordered field `K`, whenever an inequality-form LP is both primal and dual feasible, there
exist primal optimal `x` and dual optimal `y` attaining `c ⬝ᵥ x = b ⬝ᵥ y`. -/
theorem exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
    {A : Matrix m n K} {b : m → K} {c : n → K}
    (hP : ∃ x, IsIneqPrimalFeasible A b x) (hD : ∃ y, IsIneqDualFeasible A c y) :
    ∃ x y, IsIneqPrimalOptimal A b c x ∧ IsIneqDualOptimal A b c y ∧
      c ⬝ᵥ x = b ⬝ᵥ y := by
  obtain ⟨x₀, hx₀⟩ := hP; obtain ⟨y₀, hy₀⟩ := hD
  obtain ⟨z, y, hz, hy, hEq⟩ := exists_isPrimalOptimal_and_isDualOptimal_of_feasible
    ⟨Sum.elim x₀ (A *ᵥ x₀ - b), isPrimalFeasible_slack_of_ineq hx₀⟩
    ⟨y₀, isDualFeasible_slack_iff.mpr hy₀⟩
  rw [slackCost_dotProduct] at hEq
  exact ⟨fun j ↦ z (.inl j), y, isIneqPrimalOptimal_of_slack hz,
    isDualOptimal_slack_iff.mp hy, hEq⟩

/-- **Unconditional inequality-form strong LP duality from primal feasibility and boundedness
below**: over any linearly ordered field `K`, if an inequality-form LP is primal feasible and its
primal objective image is bounded below, then both primal and dual attain optimality with
`c ⬝ᵥ x = b ⬝ᵥ y`. -/
theorem exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow
    {A : Matrix m n K} {b : m → K} {c : n → K} (hfeas : ∃ x, IsIneqPrimalFeasible A b x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | IsIneqPrimalFeasible A b x})) :
    ∃ x y, IsIneqPrimalOptimal A b c x ∧ IsIneqDualOptimal A b c y ∧
      c ⬝ᵥ x = b ⬝ᵥ y := by
  obtain ⟨x₀, hx₀⟩ := hfeas; obtain ⟨δ, hδ⟩ := hbdd
  have hbdd' :
      BddBelow ((slackCost (m := m) c ⬝ᵥ ·) '' {z | IsPrimalFeasible (slackMatrix A) b z}) :=
    ⟨δ, by rintro _ ⟨z, hz, rfl⟩; change δ ≤ slackCost (m := m) c ⬝ᵥ z
           rw [slackCost_dotProduct]; exact hδ ⟨_, isIneqPrimalFeasible_of_slack hz, rfl⟩⟩
  obtain ⟨z, y, hz, hy, hEq⟩ := exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow
    ⟨Sum.elim x₀ (A *ᵥ x₀ - b), isPrimalFeasible_slack_of_ineq hx₀⟩ hbdd'
  rw [slackCost_dotProduct] at hEq
  exact ⟨fun j ↦ z (.inl j), y, isIneqPrimalOptimal_of_slack hz,
    isDualOptimal_slack_iff.mp hy, hEq⟩

end IneqStrongDuality

section IneqRealInfSup
variable {m n : Type*}

/-- The objective value of any inequality-form primal optimal solution over `ℝ` equals the infimum
of the inequality-form primal objective image. -/
theorem IsIneqPrimalOptimal.dotProduct_eq_sInf [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} (hx : IsIneqPrimalOptimal A b c x) :
    c ⬝ᵥ x = sInf ((c ⬝ᵥ ·) '' {x' : n → ℝ | IsIneqPrimalFeasible A b x'}) :=
  (show IsLeast ((c ⬝ᵥ ·) '' {x' : n → ℝ | IsIneqPrimalFeasible A b x'}) (c ⬝ᵥ x) from
    ⟨⟨x, hx.isIneqPrimalFeasible, rfl⟩,
      by rintro _ ⟨x', hx', rfl⟩; exact hx.le_dotProduct hx'⟩).csInf_eq.symm

/-- The objective value of any inequality-form dual optimal solution over `ℝ` equals the supremum
of the inequality-form dual objective image. -/
theorem IsIneqDualOptimal.dotProduct_eq_sSup [Fintype m]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {y : m → ℝ}
    (hy : IsIneqDualOptimal A b c y) :
    b ⬝ᵥ y = sSup ((b ⬝ᵥ ·) '' {y' : m → ℝ | IsIneqDualFeasible A c y'}) :=
  (show IsGreatest ((b ⬝ᵥ ·) '' {y' : m → ℝ | IsIneqDualFeasible A c y'}) (b ⬝ᵥ y) from
    ⟨⟨y, hy.isIneqDualFeasible, rfl⟩,
      by rintro _ ⟨y', hy', rfl⟩; exact hy.dotProduct_le hy'⟩).csSup_eq.symm

/-- For an inequality-form LP over `ℝ` that is both primal and dual feasible, the infimal primal
objective value equals the supremal dual objective value. -/
theorem sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hP : ∃ x, IsIneqPrimalFeasible A b x) (hD : ∃ y, IsIneqDualFeasible A c y) :
    sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | IsIneqPrimalFeasible A b x}) =
      sSup ((b ⬝ᵥ ·) '' {y : m → ℝ | IsIneqDualFeasible A c y}) := by
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  rw [← hx.dotProduct_eq_sInf, ← hy.dotProduct_eq_sSup, hEq]

end IneqRealInfSup

/-! ### Nontrivial `Fin 2` non-vacuity and strong-duality witnesses -/

section Witnesses

/-- Positive `Fin 2` witness for `IsIneqPrimalFeasible`. -/
theorem exists_isIneqPrimalFeasible_fin2 :
    ∃ x : Fin 2 → ℝ, IsIneqPrimalFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) x :=
  ⟨fun _ ↦ 2, by simp [isIneqPrimalFeasible_iff]⟩

/-- Negative `Fin 2` witness for `IsIneqPrimalFeasible`. -/
theorem exists_not_isIneqPrimalFeasible_fin2 :
    ∃ x : Fin 2 → ℝ,
      ¬ IsIneqPrimalFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) x :=
  ⟨fun _ ↦ 0, fun h ↦ by have h0 := h.le_mulVec 0; simp at h0; norm_num at h0⟩

/-- Positive `Fin 2` witness for `IsIneqDualFeasible`. -/
theorem exists_isIneqDualFeasible_fin2 :
    ∃ y : Fin 2 → ℝ, IsIneqDualFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 2) y :=
  ⟨fun _ ↦ 1, by simp [isIneqDualFeasible_iff]⟩

/-- Negative `Fin 2` witness for `IsIneqDualFeasible` (negative multiplier violates `0 ≤ y`). -/
theorem exists_not_isIneqDualFeasible_fin2 :
    ∃ y : Fin 2 → ℝ, ¬ IsIneqDualFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 2) y :=
  ⟨fun _ ↦ -1, fun h ↦ by have h0 := h.nonneg 0; norm_num at h0⟩

/-- Positive `Fin 2` witness for `IsIneqPrimalOptimal` and `IsIneqDualOptimal` with strong
duality on a coupled `2 × 2` system. -/
theorem exists_ineqStrongDuality_witness_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c x y : Fin 2 → ℝ),
      IsIneqPrimalOptimal A b c x ∧ IsIneqDualOptimal A b c y ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hP : ∃ x, IsIneqPrimalFeasible A (fun _ ↦ 3) x :=
    ⟨fun _ ↦ 1, fun i ↦ by
        fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun _ ↦ zero_le_one⟩
  have hD : ∃ y, IsIneqDualFeasible A (fun _ ↦ 3) y :=
    ⟨fun _ ↦ 1, fun j ↦ by
        fin_cases j <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun _ ↦ zero_le_one⟩
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  exact ⟨A, fun _ ↦ 3, fun _ ↦ 3, x, y, hx, hy, hEq⟩

/-- Negative `Fin 2` witness for `IsIneqPrimalOptimal` (primal feasible yet strictly suboptimal). -/
theorem exists_not_isIneqPrimalOptimal_fin2 :
    ∃ x : Fin 2 → ℝ,
      ¬ IsIneqPrimalOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2) x :=
  ⟨fun _ ↦ 2, fun h ↦ by
    have hle := h.le_dotProduct (x' := fun _ ↦ 1) (by simp [isIneqPrimalFeasible_iff])
    simp [dotProduct] at hle⟩

/-- Negative `Fin 2` witness for `IsIneqDualOptimal` (dual feasible yet strictly suboptimal). -/
theorem exists_not_isIneqDualOptimal_fin2 :
    ∃ y : Fin 2 → ℝ,
      ¬ IsIneqDualOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2) y :=
  ⟨fun _ ↦ 1, fun h ↦ by
    have hle := h.dotProduct_le (y' := fun _ ↦ 2) (by simp [isIneqDualFeasible_iff])
    simp [dotProduct] at hle⟩

/-- Positive `Fin 2` witness for standard-form strong duality on a coupled `2 × 2` system. -/
theorem exists_standardStrongDuality_witness_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c x y : Fin 2 → ℝ),
      IsPrimalOptimal A b c x ∧ IsDualOptimal A b c y ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hP : ∃ x, IsPrimalFeasible A (fun _ ↦ 3) x :=
    ⟨fun _ ↦ 1, funext fun i ↦ by
        fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun _ ↦ zero_le_one⟩
  have hD : ∃ y, IsDualFeasible A (fun _ ↦ 3) y :=
    ⟨fun _ ↦ 1, fun j ↦ by
        fin_cases j <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  obtain ⟨x, y, hx, hy, hEq⟩ := exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP hD
  exact ⟨A, fun _ ↦ 3, fun _ ↦ 3, x, y, hx, hy, hEq⟩

end Witnesses

end LinearProgramming

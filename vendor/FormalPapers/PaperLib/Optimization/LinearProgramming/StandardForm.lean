module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Standard-form linear programs: feasibility, optimality and weak duality

Excerpt of the upstream module for programs `min {c ⬝ᵥ x | A *ᵥ x = b, 0 ≤ x}`: feasibility,
optimality, the exact duality gap, weak duality and complementary slackness, with a positive and a
negative example of each predicate. The conic, central-path and inexact-solution sections are left
out, with the conic files they import.
-/

@[expose] public section

open scoped Matrix

namespace LinearProgramming

/-! ### Standard-form LP feasibility, optimality, and duality -/

section PrimalDefs
variable {m n R : Type*} [Fintype n] [CommSemiring R] [PartialOrder R]

/-- Primal feasibility for a standard-form LP: `A *ᵥ x = b` and `0 ≤ x j` for all `j`. -/
def IsPrimalFeasible (A : Matrix m n R) (b : m → R) (x : n → R) : Prop :=
  A *ᵥ x = b ∧ ∀ j, 0 ≤ x j

lemma isPrimalFeasible_def (A : Matrix m n R) (b : m → R) (x : n → R) :
    IsPrimalFeasible A b x = (A *ᵥ x = b ∧ ∀ j, 0 ≤ x j) := rfl

variable {A : Matrix m n R} {b : m → R} {c x x' : n → R}

@[simp, grind =] lemma isPrimalFeasible_iff :
    IsPrimalFeasible A b x ↔ A *ᵥ x = b ∧ ∀ j, 0 ≤ x j := .rfl

/-- A primal feasible vector satisfies the equality constraints `A *ᵥ x = b`. -/
theorem IsPrimalFeasible.mulVec_eq (hx : IsPrimalFeasible A b x) : A *ᵥ x = b := hx.1

/-- Every coordinate of a primal feasible vector is nonnegative. -/
theorem IsPrimalFeasible.nonneg (hx : IsPrimalFeasible A b x) (j : n) : 0 ≤ x j := hx.2 j

/-- Strict primal feasibility for a standard-form LP: `A *ᵥ x = b` and `0 < x j` for all `j`. -/
def IsStrictPrimalFeasible (A : Matrix m n R) (b : m → R) (x : n → R) : Prop :=
  A *ᵥ x = b ∧ ∀ j, 0 < x j

lemma isStrictPrimalFeasible_def (A : Matrix m n R) (b : m → R) (x : n → R) :
    IsStrictPrimalFeasible A b x = (A *ᵥ x = b ∧ ∀ j, 0 < x j) := rfl

@[simp, grind =] lemma isStrictPrimalFeasible_iff :
    IsStrictPrimalFeasible A b x ↔ A *ᵥ x = b ∧ ∀ j, 0 < x j := .rfl

/-- A strictly primal feasible vector satisfies `A *ᵥ x = b`. -/
theorem IsStrictPrimalFeasible.mulVec_eq (hx : IsStrictPrimalFeasible A b x) : A *ᵥ x = b := hx.1

/-- Every coordinate of a strictly primal feasible vector is strictly positive. -/
theorem IsStrictPrimalFeasible.pos (hx : IsStrictPrimalFeasible A b x) (j : n) : 0 < x j := hx.2 j

/-- Strict primal feasibility implies primal feasibility. -/
theorem IsStrictPrimalFeasible.to_isPrimalFeasible (hx : IsStrictPrimalFeasible A b x) :
    IsPrimalFeasible A b x := ⟨hx.mulVec_eq, fun j ↦ (hx.pos j).le⟩

/-- Primal optimality for a standard-form LP: `x` is primal feasible and minimizes `c ⬝ᵥ x`. -/
def IsPrimalOptimal (A : Matrix m n R) (b : m → R) (c : n → R) (x : n → R) : Prop :=
  IsPrimalFeasible A b x ∧ ∀ x', IsPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x'

lemma isPrimalOptimal_def (A : Matrix m n R) (b : m → R) (c : n → R) (x : n → R) :
    IsPrimalOptimal A b c x =
      (IsPrimalFeasible A b x ∧ ∀ x', IsPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x') := rfl

@[simp, grind =] lemma isPrimalOptimal_iff :
    IsPrimalOptimal A b c x ↔
      IsPrimalFeasible A b x ∧ ∀ x', IsPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x' := .rfl

/-- A primal optimal vector is primal feasible. -/
theorem IsPrimalOptimal.isPrimalFeasible (hx : IsPrimalOptimal A b c x) :
    IsPrimalFeasible A b x := hx.1

/-- A primal optimal vector minimizes `c ⬝ᵥ x` over all primal feasible vectors. -/
theorem IsPrimalOptimal.le_dotProduct (hx : IsPrimalOptimal A b c x)
    (hx' : IsPrimalFeasible A b x') : c ⬝ᵥ x ≤ c ⬝ᵥ x' := hx.2 x' hx'

end PrimalDefs

section DualDefs
variable {m n R : Type*} [Fintype m] [CommSemiring R] [PartialOrder R]

/-- Dual feasibility for a standard-form LP: `(Aᵀ *ᵥ y) j ≤ c j` for all `j`. -/
def IsDualFeasible (A : Matrix m n R) (c : n → R) (y : m → R) : Prop :=
  ∀ j, (Aᵀ *ᵥ y) j ≤ c j

lemma isDualFeasible_def (A : Matrix m n R) (c : n → R) (y : m → R) :
    IsDualFeasible A c y = (∀ j, (Aᵀ *ᵥ y) j ≤ c j) := rfl

variable {A : Matrix m n R} {b y y' : m → R} {c : n → R}

@[simp, grind =] lemma isDualFeasible_iff :
    IsDualFeasible A c y ↔ ∀ j, (Aᵀ *ᵥ y) j ≤ c j := .rfl

/-- Coordinatewise inequality for a dual feasible vector. -/
theorem IsDualFeasible.le (hy : IsDualFeasible A c y) (j : n) : (Aᵀ *ᵥ y) j ≤ c j := hy j

/-- Dual optimality for a standard-form LP: `y` is dual feasible and maximizes `b ⬝ᵥ y`. -/
def IsDualOptimal (A : Matrix m n R) (b : m → R) (c : n → R) (y : m → R) : Prop :=
  IsDualFeasible A c y ∧ ∀ y', IsDualFeasible A c y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y

lemma isDualOptimal_def (A : Matrix m n R) (b : m → R) (c : n → R) (y : m → R) :
    IsDualOptimal A b c y =
      (IsDualFeasible A c y ∧ ∀ y', IsDualFeasible A c y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y) := rfl

@[simp, grind =] lemma isDualOptimal_iff :
    IsDualOptimal A b c y ↔
      IsDualFeasible A c y ∧ ∀ y', IsDualFeasible A c y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y := .rfl

/-- A dual optimal vector is dual feasible. -/
theorem IsDualOptimal.isDualFeasible (hy : IsDualOptimal A b c y) : IsDualFeasible A c y := hy.1

/-- A dual optimal vector maximizes `b ⬝ᵥ y` over all dual feasible vectors. -/
theorem IsDualOptimal.dotProduct_le (hy : IsDualOptimal A b c y)
    (hy' : IsDualFeasible A c y') : b ⬝ᵥ y' ≤ b ⬝ᵥ y := hy.2 y' hy'

end DualDefs

section DualSlack
variable {m n R : Type*} [Fintype m] [CommRing R]

/-- Dual slack vector `c - Aᵀ *ᵥ y` associated with a dual multiplier `y`. -/
def dualSlack (A : Matrix m n R) (c : n → R) (y : m → R) : n → R := c - Aᵀ *ᵥ y

lemma dualSlack_def (A : Matrix m n R) (c : n → R) (y : m → R) :
    dualSlack A c y = c - Aᵀ *ᵥ y := rfl

@[simp, grind =] lemma dualSlack_apply (A : Matrix m n R) (c : n → R) (y : m → R) (j : n) :
    dualSlack A c y j = c j - (Aᵀ *ᵥ y) j := rfl

/-- Splitting identity `Aᵀ *ᵥ y + dualSlack A c y = c`. -/
@[simp] theorem transpose_mulVec_add_dualSlack (A : Matrix m n R) (c : n → R) (y : m → R) :
    Aᵀ *ᵥ y + dualSlack A c y = c := add_sub_cancel _ _

variable [PartialOrder R] [IsOrderedRing R]

/-- Every coordinate of `dualSlack A c y` for a dual feasible `y` is nonnegative. -/
theorem IsDualFeasible.dualSlack_nonneg {A : Matrix m n R} {c : n → R} {y : m → R}
    (hy : IsDualFeasible A c y) (j : n) : 0 ≤ dualSlack A c y j := sub_nonneg.mpr (hy.le j)

/-- Dual feasibility is equivalent to coordinatewise nonnegativity of `dualSlack A c y`. -/
theorem isDualFeasible_iff_dualSlack_nonneg {A : Matrix m n R} {c : n → R} {y : m → R} :
    IsDualFeasible A c y ↔ ∀ j, 0 ≤ dualSlack A c y j :=
  forall_congr' fun j ↦ by rw [dualSlack_apply, sub_nonneg]

end DualSlack

section WeakDualitySemiring
variable {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R] [PartialOrder R]
  [IsOrderedRing R]

/-- **Weak LP duality** over an ordered commutative semiring: for any primal feasible `x` and dual
feasible `y`, `b ⬝ᵥ y ≤ c ⬝ᵥ x`. -/
theorem weak_duality {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}
    (hx : IsPrimalFeasible A b x) (hy : IsDualFeasible A c y) : b ⬝ᵥ y ≤ c ⬝ᵥ x := by
  rw [← hx.mulVec_eq, dotProduct_comm (A *ᵥ x) y, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hy.le j) (hx.nonneg j)

end WeakDualitySemiring

section DualityRing
variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] [PartialOrder R]
  {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}

/-- Exact standard-form LP duality gap identity: for any primal feasible `x` and any `y`,
`c ⬝ᵥ x - b ⬝ᵥ y = dualSlack A c y ⬝ᵥ x`. -/
theorem primalObj_sub_dualObj_eq (y : m → R) (hx : IsPrimalFeasible A b x) :
    c ⬝ᵥ x - b ⬝ᵥ y = dualSlack A c y ⬝ᵥ x := by
  rw [← hx.mulVec_eq, dotProduct_comm (A *ᵥ x) y, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← sub_dotProduct, ← dualSlack_def]

/-- Zero duality gap is equivalent to vanishing of `dualSlack A c y ⬝ᵥ x`. -/
theorem primalObj_eq_dualObj_iff_dualSlack_dotProduct_eq_zero (hx : IsPrimalFeasible A b x) :
    c ⬝ᵥ x = b ⬝ᵥ y ↔ dualSlack A c y ⬝ᵥ x = 0 := by
  rw [← sub_eq_zero, primalObj_sub_dualObj_eq y hx]

variable [IsOrderedRing R]

/-- **Complementary slackness characterization**: for primal feasible `x` and dual feasible `y`,
`c ⬝ᵥ x = b ⬝ᵥ y` holds if and only if `dualSlack A c y j * x j = 0` for every `j`. -/
theorem complementary_slackness_iff (hx : IsPrimalFeasible A b x) (hy : IsDualFeasible A c y) :
    c ⬝ᵥ x = b ⬝ᵥ y ↔ ∀ j, dualSlack A c y j * x j = 0 := by
  rw [primalObj_eq_dualObj_iff_dualSlack_dotProduct_eq_zero hx, dotProduct,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hy.dualSlack_nonneg j) (hx.nonneg j)]
  simp

/-- Complementary slackness certifies primal optimality. -/
theorem isPrimalOptimal_of_complementary_slackness (hx : IsPrimalFeasible A b x)
    (hy : IsDualFeasible A c y) (hcs : ∀ j, dualSlack A c y j * x j = 0) :
    IsPrimalOptimal A b c x :=
  ⟨hx, fun _ hx' ↦ ((complementary_slackness_iff hx hy).mpr hcs).trans_le (weak_duality hx' hy)⟩

/-- Complementary slackness certifies dual optimality. -/
theorem isDualOptimal_of_complementary_slackness (hx : IsPrimalFeasible A b x)
    (hy : IsDualFeasible A c y) (hcs : ∀ j, dualSlack A c y j * x j = 0) :
    IsDualOptimal A b c y :=
  ⟨hy, fun _ hy' ↦ (weak_duality hx hy').trans_eq ((complementary_slackness_iff hx hy).mpr hcs)⟩

end DualityRing

/-! ### Nontrivial `Fin 2` non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive `Fin 2` witness for `IsPrimalFeasible`. -/
theorem exists_isPrimalFeasible_fin2 :
    ∃ x : Fin 2 → ℝ, IsPrimalFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) x :=
  ⟨fun _ ↦ 1, by simp [isPrimalFeasible_iff]⟩

/-- Negative `Fin 2` witness for `IsPrimalFeasible`. -/
theorem exists_not_isPrimalFeasible_fin2 :
    ∃ x : Fin 2 → ℝ, ¬ IsPrimalFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) x :=
  ⟨fun _ ↦ 0, fun h ↦ by have h0 := congrFun h.mulVec_eq 0; simp at h0⟩

/-- Positive `Fin 2` witness for `IsStrictPrimalFeasible`. -/
theorem exists_isStrictPrimalFeasible_fin2 :
    ∃ x : Fin 2 → ℝ, IsStrictPrimalFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) x :=
  ⟨fun _ ↦ 1, by simp [isStrictPrimalFeasible_iff]⟩

/-- Negative `Fin 2` witness for `IsStrictPrimalFeasible`. -/
theorem exists_not_isStrictPrimalFeasible_fin2 :
    ∃ x : Fin 2 → ℝ, ¬ IsStrictPrimalFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) x :=
  ⟨fun _ ↦ 0, fun h ↦ (lt_irrefl (0 : ℝ)) (h.pos 0)⟩

/-- Positive `Fin 2` witness for `IsDualFeasible`. -/
theorem exists_isDualFeasible_fin2 :
    ∃ y : Fin 2 → ℝ, IsDualFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 2) y :=
  ⟨fun _ ↦ 1, by rw [isDualFeasible_iff]; intro j; simp⟩

/-- Negative `Fin 2` witness for `IsDualFeasible`. -/
theorem exists_not_isDualFeasible_fin2 :
    ∃ y : Fin 2 → ℝ, ¬ IsDualFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 2) y :=
  ⟨fun _ ↦ 3, fun h ↦ by have h0 := h.le 0; simp at h0; norm_num at h0⟩

/-- Positive `Fin 2` witness for `IsPrimalOptimal`. -/
theorem exists_isPrimalOptimal_fin2 :
    ∃ x : Fin 2 → ℝ,
      IsPrimalOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2) x :=
  ⟨fun _ ↦ 1, isPrimalOptimal_of_complementary_slackness (y := fun _ ↦ 2)
    (by simp [isPrimalFeasible_iff]) (by simp [isDualFeasible_iff])
    (fun j ↦ by simp [dualSlack_apply])⟩

/-- Negative `Fin 2` witness for `IsPrimalOptimal`. -/
theorem exists_not_isPrimalOptimal_fin2 :
    ∃ x : Fin 2 → ℝ,
      ¬ IsPrimalOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2) x :=
  ⟨fun _ ↦ 0, fun h ↦ by have h0 := congrFun h.isPrimalFeasible.mulVec_eq 0; simp at h0⟩

/-- Positive `Fin 2` witness for `IsDualOptimal`. -/
theorem exists_isDualOptimal_fin2 :
    ∃ y : Fin 2 → ℝ,
      IsDualOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2) y :=
  ⟨fun _ ↦ 2, isDualOptimal_of_complementary_slackness (x := fun _ ↦ 1)
    (by simp [isPrimalFeasible_iff]) (by simp [isDualFeasible_iff])
    (fun j ↦ by simp [dualSlack_apply])⟩

/-- Negative `Fin 2` witness for `IsDualOptimal` (dual feasible yet strictly suboptimal). -/
theorem exists_not_isDualOptimal_fin2 :
    ∃ y : Fin 2 → ℝ,
      ¬ IsDualOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2) y := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
  have hle := h.dotProduct_le (y' := fun _ ↦ 2) (by simp [isDualFeasible_iff])
  simp [dotProduct] at hle

end Witnesses

end LinearProgramming

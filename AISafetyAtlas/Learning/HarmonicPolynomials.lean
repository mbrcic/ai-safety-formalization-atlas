module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Complex.Basic

import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-!
# Harmonic polynomials

Polynomials in `n` real variables with complex coefficients. The Laplacian is the sum of the second partial derivatives, and a polynomial is harmonic if its Laplacian is zero.

* `laplacian`, `harmonic` -- the Laplacian, and the harmonic polynomials that are homogeneous of degree `d`.
* `rotate`, `laplacian_rotate`, `rotate_mem_harmonic` -- a linear map that keeps lengths moves the variables; the Laplacian commutes with it, so it keeps the harmonic polynomials.
* `harmonic_sup_multiples` -- each homogeneous polynomial is a harmonic one plus the squared length times one of degree two less.
* `finrank_harmonic_succ`, `finrank_harmonic_mono`, `finrank_harmonic_le_of_lt` -- how many harmonic polynomials each degree has, and that a higher degree has no fewer, as long as it has any.
* `sum_finrank_harmonic`, `sum_finrank_harmonic_le` -- how many there are of degree at most `D`, and that degree `D + 1` alone has at least as many if `D + 2 ≤ n`.
* `eq_zero_of_fixed`, `smul_eq_of_fixed` -- in at least two variables, the harmonic polynomials of one degree that every linear map fixing an axis keeps are proportional; one that also vanishes on the axis is zero.
* `eq_zero_of_value_unit_eq` -- harmonic polynomials of different degrees that agree on the unit sphere are both zero.

## Provenance

These are standard facts of harmonic analysis on spheres, which the notes of Wu (Example 4) and Hilton (sections 4 and 7) use.
-/

namespace AISafetyAtlas.Learning.HarmonicPolynomials

open MvPolynomial Finset
open scoped ComplexConjugate

variable {n : ℕ}

/-! ### The Laplacian -/

/-- **The Laplacian** of a polynomial in `n` variables. -/
@[expose] public noncomputable def laplacian (n : ℕ) : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  ∑ i, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

public theorem laplacian_apply (p : MvPolynomial (Fin n) ℂ) : laplacian n p = ∑ i, pderiv i (pderiv i p) := by
  simp [laplacian]

/-- **Harmonic polynomials of degree `d`**: homogeneous of degree `d`, with Laplacian zero. -/
@[expose] public noncomputable def harmonic (n d : ℕ) : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
  homogeneousSubmodule (Fin n) ℂ d ⊓ LinearMap.ker (laplacian n)

public theorem mem_harmonic {d : ℕ} {p : MvPolynomial (Fin n) ℂ} : p ∈ harmonic n d ↔ p.IsHomogeneous d ∧ laplacian n p = 0 := Iff.rfl

/-- The Laplacian lowers the degree by two. -/
public theorem IsHomogeneous.laplacian {d : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p.IsHomogeneous d) : (laplacian n p).IsHomogeneous (d - 2) := by
  rw [laplacian_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have := (hp.pderiv (i := i)).pderiv (i := i)
  rwa [Nat.sub_sub] at this

/-! ### Rotations -/

/-- **A linear map that keeps lengths, acting on polynomials**: `rotate R p` is the polynomial `x ↦ p (R x)`. -/
@[expose] public noncomputable def rotate (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval fun i => ∑ j, C ((R (EuclideanSpace.single j 1) i : ℝ) : ℂ) * X j

/-- The value of a polynomial at a real point. -/
@[expose] public noncomputable def value (p : MvPolynomial (Fin n) ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ := eval (fun i => (x i : ℂ)) p

private theorem apply_eq_sum (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : R x i = ∑ j, R (EuclideanSpace.single j 1) i * x j := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x]
  simp [map_sum, map_smul, mul_comm]

public theorem value_rotate (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (p : MvPolynomial (Fin n) ℂ) (x : EuclideanSpace ℝ (Fin n)) : value (rotate R p) x = value p (R x) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [value, rotate]
  | add p q hp hq => simp only [value, map_add] at *; rw [hp, hq]
  | mul_X p j hp => simp only [value, map_mul] at *; rw [hp]; simp [apply_eq_sum R x j, rotate]

/-- **The chain rule** for a substitution of the variables. -/
private theorem pderiv_aeval (g : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    pderiv i (aeval g p) = ∑ j, aeval g (pderiv j p) * pderiv i (g j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, pderiv_X, aeval_X, add_mul, sum_add_distrib, mul_sum, Pi.single_apply, apply_ite (aeval g), map_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_ite_eq, mem_univ, if_true]
    simp only [mul_assoc]

private theorem pderiv_rotate (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    pderiv i (rotate R p) = ∑ j, C ((R (EuclideanSpace.single i 1) j : ℝ) : ℂ) * rotate R (pderiv j p) := by
  rw [rotate, pderiv_aeval]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm]; congr 1
  simp [map_sum, pderiv_X, Pi.single_apply]

/-- The rows of a map that keeps lengths are orthonormal too. -/
private theorem rows (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    ∑ i, R (EuclideanSpace.single i 1) j * R (EuclideanSpace.single i 1) k = if j = k then 1 else 0 := by
  have e (i l : Fin n) : R (EuclideanSpace.single i 1) l = R.symm (EuclideanSpace.single l 1) i := by
    have := R.inner_map_map (R.symm (EuclideanSpace.single l 1)) (EuclideanSpace.single i 1)
    simp only [LinearIsometryEquiv.apply_symm_apply, EuclideanSpace.inner_single_left, map_one, one_mul, EuclideanSpace.inner_single_right] at this
    simpa [inner, mul_comm] using this
  simp only [e]
  have h1 : ∑ i, R.symm (EuclideanSpace.single j 1) i * R.symm (EuclideanSpace.single k 1) i = inner ℝ (R.symm (EuclideanSpace.single j 1)) (R.symm (EuclideanSpace.single k 1)) := by
    rw [PiLp.inner_apply]; exact sum_congr rfl fun i _ => by simp [mul_comm]
  rw [h1, R.symm.inner_map_map, EuclideanSpace.inner_single_left]
  simp

/-- **The Laplacian commutes with rotations.** -/
public theorem laplacian_rotate (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (p : MvPolynomial (Fin n) ℂ) :
    laplacian n (rotate R p) = rotate R (laplacian n p) := by
  simp only [laplacian_apply, map_sum]
  simp_rw [pderiv_rotate, map_sum, pderiv_C_mul, pderiv_rotate, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp_rw [← mul_assoc, ← C_mul, ← sum_mul, ← map_sum, ← Complex.ofReal_mul, ← Complex.ofReal_sum, rows R j]
  simp [apply_ite]

/-- Rotations keep the degree. -/
public theorem IsHomogeneous.rotate {d : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p.IsHomogeneous d) (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (HarmonicPolynomials.rotate R p).IsHomogeneous d := by
  have := hp.aeval (fun i => ∑ j, C ((R (EuclideanSpace.single j 1) i : ℝ) : ℂ) * X j) (n := 1) fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
  simpa [HarmonicPolynomials.rotate] using this

/-- **Rotations keep harmonic polynomials harmonic.** -/
public theorem rotate_mem_harmonic {d : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p ∈ harmonic n d) (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    rotate R p ∈ harmonic n d :=
  ⟨IsHomogeneous.rotate (mem_harmonic.1 hp).1 R, LinearMap.mem_ker.2 (by rw [laplacian_rotate, (mem_harmonic.1 hp).2, map_zero])⟩

/-! ### The Fischer product -/

/-- The factorial `s!` of a multi-index. -/
private noncomputable def fact (s : Fin n →₀ ℕ) : ℝ := ∏ i, ((s i).factorial : ℝ)

private theorem fact_pos (s : Fin n →₀ ℕ) : 0 < fact s := prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _

private theorem fact_add_single (s : Fin n →₀ ℕ) (i : Fin n) : fact (s + Finsupp.single i 1) = fact s * (s i + 1) := by
  unfold fact
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => ((s j).factorial : ℝ)) (mem_univ i)]
  have h : ∀ j ∈ univ.erase i, ((((s + Finsupp.single i 1 : Fin n →₀ ℕ)) j).factorial : ℝ) = (s j).factorial := fun j hj => by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hj), add_zero]
  rw [prod_congr rfl h]
  simp [Nat.factorial_succ]; ring

/-- The Fischer product of two polynomials. Multiplying by a variable and differentiating by it are adjoint for it. -/
private noncomputable def fischer (p q : MvPolynomial (Fin n) ℂ) : ℂ := ∑ s ∈ p.support, (fact s : ℂ) * coeff s p * conj (coeff s q)

private theorem fischer_eq (t : Finset (Fin n →₀ ℕ)) {p q : MvPolynomial (Fin n) ℂ} (h : ∀ s, coeff s p ≠ 0 → coeff s q ≠ 0 → s ∈ t) :
    fischer p q = ∑ s ∈ t, (fact s : ℂ) * coeff s p * conj (coeff s q) := by
  classical
  unfold fischer
  rw [sum_subset (subset_union_left (s₂ := t)) fun s _ hs => by simp [notMem_support_iff.1 hs]]
  refine (sum_subset subset_union_right fun s hs hst => ?_).symm
  have hp : coeff s p ≠ 0 := by
    rcases mem_union.1 hs with h1 | h1
    · exact mem_support_iff.1 h1
    · exact absurd h1 hst
  have hq : coeff s q = 0 := by by_contra hq; exact hst (h s hp hq)
  simp [hq]

private theorem fischer_zero_right (p : MvPolynomial (Fin n) ℂ) : fischer p 0 = 0 := by simp [fischer]

private theorem fischer_add_left (p p' q : MvPolynomial (Fin n) ℂ) : fischer (p + p') q = fischer p q + fischer p' q := by
  classical
  have u : ∀ r : MvPolynomial (Fin n) ℂ, ∀ s, coeff s r ≠ 0 → (r = p ∨ r = p' ∨ r = p + p') → s ∈ p.support ∪ p'.support := by
    rintro r s hr (rfl | rfl | rfl)
    · exact mem_union_left _ (mem_support_iff.2 hr)
    · exact mem_union_right _ (mem_support_iff.2 hr)
    · by_contra hs
      simp only [mem_union, mem_support_iff, not_or, not_not] at hs
      simp [hs.1, hs.2] at hr
  rw [fischer_eq (p.support ∪ p'.support) fun s h _ => u _ s h (Or.inr (Or.inr rfl)), fischer_eq (p.support ∪ p'.support) fun s h _ => u _ s h (Or.inl rfl),
    fischer_eq (p.support ∪ p'.support) fun s h _ => u _ s h (Or.inr (Or.inl rfl)), ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp [coeff_add]; ring

private theorem fischer_add_right (p q q' : MvPolynomial (Fin n) ℂ) : fischer p (q + q') = fischer p q + fischer p q' := by
  simp [fischer, mul_add, sum_add_distrib]

private theorem fischer_sum_left {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℂ) (q : MvPolynomial (Fin n) ℂ) : fischer (∑ i ∈ s, f i) q = ∑ i ∈ s, fischer (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, fischer_add_left, ih]

private theorem fischer_sum_right {ι : Type*} (s : Finset ι) (p : MvPolynomial (Fin n) ℂ) (f : ι → MvPolynomial (Fin n) ℂ) : fischer p (∑ i ∈ s, f i) = ∑ i ∈ s, fischer p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, fischer_add_right, ih]

/-- **Multiplying by a variable is adjoint to differentiating by it.** -/
private theorem fischer_X_mul (i : Fin n) (p q : MvPolynomial (Fin n) ℂ) : fischer (X i * p) q = fischer p (pderiv i q) := by
  classical
  let e : (Fin n →₀ ℕ) ↪ (Fin n →₀ ℕ) := ⟨(· + Finsupp.single i 1), add_left_injective _⟩
  rw [fischer_eq (p.support.map e), fischer, sum_map]
  · refine sum_congr rfl fun s _ => ?_
    simp only [e, Function.Embedding.coeFn_mk, mul_comm (X i) p, coeff_mul_X, coeff_pderiv, fact_add_single]
    simp [map_mul]; ring
  · intro s h1 _
    rw [coeff_X_mul'] at h1
    split_ifs at h1 with hs
    · refine mem_map.2 ⟨s - Finsupp.single i 1, mem_support_iff.2 h1, ?_⟩
      simp only [e, Function.Embedding.coeFn_mk]
      exact tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hs)))
    · exact absurd rfl h1

/-- The squared length `x₁² + ⋯ + xₙ²`. -/
@[expose] public noncomputable def sqLength (n : ℕ) : MvPolynomial (Fin n) ℂ := ∑ i, X i ^ 2

/-- **Multiplying by the squared length is adjoint to the Laplacian.** -/
private theorem fischer_sqLength_mul (p q : MvPolynomial (Fin n) ℂ) : fischer (sqLength n * p) q = fischer p (laplacian n q) := by
  rw [sqLength, sum_mul, fischer_sum_left, laplacian_apply, fischer_sum_right]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_two, mul_assoc, fischer_X_mul, fischer_X_mul]

private theorem eq_zero_of_fischer_self {p : MvPolynomial (Fin n) ℂ} (h : fischer p p = 0) : p = 0 := by
  by_contra hp
  obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 fun h => hp (support_eq_empty.1 h)
  have pos : 0 < (fischer p p).re := by
    rw [fischer, Complex.re_sum]
    refine sum_pos' (fun t _ => ?_) ⟨s, hs, ?_⟩
    · rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (fact_pos t).le (Complex.normSq_nonneg _)
    · rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_pos (fact_pos s) (Complex.normSq_pos.2 (mem_support_iff.1 hs))
  simp [h] at pos

/-! ### Harmonic and other polynomials -/

public instance finiteDimensional_homogeneous (d : ℕ) : FiniteDimensional ℂ (homogeneousSubmodule (Fin n) ℂ d) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ d)

public instance finiteDimensional_harmonic (d : ℕ) : FiniteDimensional ℂ (harmonic n d) := Submodule.finiteDimensional_of_le inf_le_left

/-- **The number of monomials of degree `d` in `n` variables.** -/
public theorem finrank_homogeneous (d : ℕ) : Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ d) = (n + d - 1).choose d := by
  have hs : {s : Fin n →₀ ℕ | s.degree = d} = ((univ.finsuppAntidiag d : Finset (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)) := by
    ext s
    have : s.degree = ∑ i, s i := (sum_subset (subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.1 hi)
    simp [mem_finsuppAntidiag, this]
  rw [homogeneousSubmodule_eq_finsupp_supported, hs, (AddMonoidAlgebra.supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self]
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin]

private theorem sqLength_ne_zero (hn : 0 < n) : sqLength n ≠ 0 := by
  intro h
  have := congrArg (eval fun _ => (1 : ℂ)) h
  simp [sqLength] at this; omega

private theorem isHomogeneous_sqLength : (sqLength n).IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2

/-- The squared length times the polynomials of degree `d`. -/
private noncomputable def multiples (n d : ℕ) : Submodule ℂ (MvPolynomial (Fin n) ℂ) := (homogeneousSubmodule (Fin n) ℂ d).map (LinearMap.mulLeft ℂ (sqLength n))

private theorem multiples_le (d : ℕ) : multiples n d ≤ homogeneousSubmodule (Fin n) ℂ (d + 2) := by
  rintro _ ⟨q, hq, rfl⟩
  have := isHomogeneous_sqLength.mul hq
  rw [add_comm] at this
  exact this

private theorem harmonic_inf_multiples (d : ℕ) : harmonic n (d + 2) ⊓ multiples n d = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hx, q, -, rfl⟩
  rw [Submodule.mem_bot]
  apply eq_zero_of_fischer_self
  rw [LinearMap.mulLeft_apply, fischer_sqLength_mul, ← LinearMap.mulLeft_apply (R := ℂ), (mem_harmonic.1 hx).2, fischer_zero_right]

/-- **Every homogeneous polynomial is a harmonic one plus the squared length times one of lower degree**, and the two parts meet only in zero. So the harmonic polynomials of degree `d + 2` have as many dimensions as all polynomials of this degree, less those of degree `d`. -/
public theorem harmonic_sup_multiples (hn : 0 < n) (d : ℕ) :
    harmonic n (d + 2) ⊔ (homogeneousSubmodule (Fin n) ℂ d).map (LinearMap.mulLeft ℂ (sqLength n)) = homogeneousSubmodule (Fin n) ℂ (d + 2) ∧
      Module.finrank ℂ (harmonic n (d + 2)) + Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ d) = Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ (d + 2)) := by
  have fm : Module.finrank ℂ (multiples n d) = Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ d) :=
    (Submodule.equivMapOfInjective _ (mul_right_injective₀ (sqLength_ne_zero hn)) _).finrank_eq.symm
  have : FiniteDimensional ℂ (multiples n d) := Submodule.finiteDimensional_of_le (multiples_le d)
  let L : homogeneousSubmodule (Fin n) ℂ (d + 2) →ₗ[ℂ] homogeneousSubmodule (Fin n) ℂ d := (laplacian n).restrict fun p hp => by
    have := IsHomogeneous.laplacian (n := n) hp
    simpa using this
  have kerL : (LinearMap.ker L).map (homogeneousSubmodule (Fin n) ℂ (d + 2)).subtype = harmonic n (d + 2) := by
    ext p; constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨q.2, LinearMap.mem_ker.2 ?_⟩
      have := congrArg Subtype.val (LinearMap.mem_ker.1 hq)
      simpa [L] using this
    · intro hp
      refine ⟨⟨p, hp.1⟩, LinearMap.mem_ker.2 (Subtype.ext ?_), rfl⟩
      simpa [L] using LinearMap.mem_ker.1 hp.2
  have fk : Module.finrank ℂ (LinearMap.ker L) = Module.finrank ℂ (harmonic n (d + 2)) := by
    rw [← kerL]; exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
  have rn := LinearMap.finrank_range_add_finrank_ker L
  have rl : Module.finrank ℂ (LinearMap.range L) ≤ Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ d) := Submodule.finrank_le _
  have fs := Submodule.finrank_sup_add_finrank_inf_eq (harmonic n (d + 2)) (multiples n d)
  rw [harmonic_inf_multiples, finrank_bot] at fs
  have le : harmonic n (d + 2) ⊔ multiples n d ≤ homogeneousSubmodule (Fin n) ℂ (d + 2) := sup_le inf_le_left (multiples_le d)
  have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
  refine ⟨eq, ?_⟩
  have eq' : harmonic n (d + 2) ⊔ multiples n d = homogeneousSubmodule (Fin n) ℂ (d + 2) := eq
  rw [eq'] at fs
  omega

private theorem eq_C_of_degree_zero {p : MvPolynomial (Fin n) ℂ} (hp : p.IsHomogeneous 0) : p = C (coeff 0 p) :=
  totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hp)

/-- Constants and linear polynomials are harmonic. -/
public theorem harmonic_eq_of_le_one {d : ℕ} (hd : d ≤ 1) : harmonic n d = homogeneousSubmodule (Fin n) ℂ d := by
  refine le_antisymm inf_le_left fun p hp => ⟨hp, LinearMap.mem_ker.2 ?_⟩
  rw [laplacian_apply]
  refine sum_eq_zero fun i _ => ?_
  have h0 : (pderiv i p).IsHomogeneous 0 := by
    have := IsHomogeneous.pderiv (i := i) hp
    rwa [show d - 1 = 0 by omega] at this
  rw [eq_C_of_degree_zero h0, pderiv_C]

/-- **The dimension of the harmonic polynomials**: `1` in degree `0`. -/
public theorem finrank_harmonic_zero : Module.finrank ℂ (harmonic n 0) = 1 := by
  rw [harmonic_eq_of_le_one (by norm_num), finrank_homogeneous]; simp

/-- **The dimension of the harmonic polynomials** in degree `d + 1` and `m + 2` variables: `C(m + d + 1, d + 1) + C(m + d, d)`. For three variables this is `2 d + 3`. -/
public theorem finrank_harmonic_succ (m d : ℕ) : Module.finrank ℂ (harmonic (m + 2) (d + 1)) = (m + d + 1).choose (d + 1) + (m + d).choose d := by
  rcases d with _ | e
  · rw [harmonic_eq_of_le_one le_rfl, finrank_homogeneous]; simp
  · have h := (harmonic_sup_multiples (n := m + 2) (by omega) e).2
    rw [finrank_homogeneous, finrank_homogeneous, show m + 2 + (e + 2) - 1 = m + e + 3 by omega, show m + 2 + e - 1 = m + e + 1 by omega] at h
    have p1 : (m + e + 3).choose (e + 2) = (m + e + 2).choose (e + 1) + (m + e + 2).choose (e + 2) := Nat.choose_succ_succ _ _
    have p2 : (m + e + 2).choose (e + 1) = (m + e + 1).choose e + (m + e + 1).choose (e + 1) := Nat.choose_succ_succ _ _
    show Module.finrank ℂ (harmonic (m + 2) (e + 2)) = (m + e + 2).choose (e + 2) + (m + e + 1).choose (e + 1)
    omega

private theorem choose_le_succ (m d : ℕ) : (m + d).choose d ≤ (m + d + 1).choose (d + 1) := by
  rw [← Nat.choose_symm_add, show m + d + 1 = m + (d + 1) by omega, ← Nat.choose_symm_add]
  exact Nat.choose_le_choose m (by omega)

/-- **The harmonic polynomials do not get fewer as the degree grows**, in at least two variables. -/
public theorem finrank_harmonic_mono (m : ℕ) : Monotone fun d => Module.finrank ℂ (harmonic (m + 2) d) := by
  refine monotone_nat_of_le_succ fun d => ?_
  rcases d with _ | d
  · simp only [finrank_harmonic_zero, finrank_harmonic_succ]; simp
  · simp only [finrank_harmonic_succ]
    have h1 : (m + d + 1).choose (d + 1) ≤ (m + d + 2).choose (d + 2) := choose_le_succ m (d + 1)
    have h2 : (m + d).choose d ≤ (m + d + 1).choose (d + 1) := choose_le_succ m d
    show (m + d + 1).choose (d + 1) + (m + d).choose d ≤ (m + d + 2).choose (d + 2) + (m + d + 1).choose (d + 1)
    omega

/-- The number of harmonic polynomials of degree at most `d + 1` in `m + 2` variables, all degrees together. In `n` variables and up to degree `D` it is `C(n + D, n) - C(n + D - 2, n)`. -/
public theorem sum_finrank_harmonic (m d : ℕ) : ∑ i ∈ Finset.range (d + 2), Module.finrank ℂ (harmonic (m + 2) i) = (m + d + 2).choose (d + 1) + (m + d + 1).choose d := by
  induction d with
  | zero => rw [Finset.sum_range_succ, Finset.sum_range_one, finrank_harmonic_zero, finrank_harmonic_succ]; simp; omega
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, finrank_harmonic_succ]
    have p1 : (m + d + 3).choose (d + 2) = (m + d + 2).choose (d + 1) + (m + d + 2).choose (d + 2) := Nat.choose_succ_succ _ _
    have p2 : (m + d + 2).choose (d + 1) = (m + d + 1).choose d + (m + d + 1).choose (d + 1) := Nat.choose_succ_succ _ _
    show _ + _ + ((m + d + 2).choose (d + 2) + (m + d + 1).choose (d + 1)) = (m + d + 3).choose (d + 2) + (m + d + 2).choose (d + 1)
    omega

/-- **The next degree has as many harmonic polynomials as all lower degrees together**, as long as the degree is small against the number `n` of variables: `D + 2 ≤ n`. -/
public theorem sum_finrank_harmonic_le {D : ℕ} (h : D + 2 ≤ n) : ∑ i ∈ Finset.range (D + 1), Module.finrank ℂ (harmonic n i) ≤ Module.finrank ℂ (harmonic n (D + 1)) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  rcases D with _ | d
  · rw [Finset.sum_range_one, finrank_harmonic_zero, finrank_harmonic_succ]; simp
  · rw [sum_finrank_harmonic, finrank_harmonic_succ]
    show (p + d + 2).choose (d + 1) + (p + d + 1).choose d ≤ (p + d + 2).choose (d + 2) + (p + d + 1).choose (d + 1)
    have a := Nat.choose_succ_right_eq (p + d + 2) (d + 1)
    have b := Nat.choose_succ_right_eq (p + d + 1) d
    rw [show p + d + 2 - (d + 1) = p + 1 by omega] at a
    rw [show p + d + 1 - d = p + 1 by omega] at b
    refine add_le_add ?_ ?_
    · refine Nat.le_of_mul_le_mul_right (c := p + 1) ?_ (by omega)
      rw [← a]; exact Nat.mul_le_mul_left _ (by omega)
    · refine Nat.le_of_mul_le_mul_right (c := p + 1) ?_ (by omega)
      rw [← b]; exact Nat.mul_le_mul_left _ (by omega)

/-! ### Harmonic polynomials that only depend on the angle to one direction -/

private theorem pderiv_comm (i j : Fin n) (p : MvPolynomial (Fin n) ℂ) : pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, pderiv_X, hp, Pi.single_apply]
    split_ifs <;> simp <;> ring

private theorem laplacian_pderiv (i : Fin n) (p : MvPolynomial (Fin n) ℂ) : laplacian n (pderiv i p) = pderiv i (laplacian n p) := by
  simp only [laplacian_apply, map_sum]
  exact sum_congr rfl fun j _ => by rw [pderiv_comm j i, pderiv_comm j i (pderiv j p)]

/-- A homogeneous polynomial of degree `d` takes the value `t ^ d` times as large at `t • x`. -/
public theorem value_smul {d : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p.IsHomogeneous d) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : value p (t • x) = (t : ℂ) ^ d * value p x := by
  simp only [value, eval_eq', mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hd : ∑ i, s i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.1 hs)
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, hd]
  ring

/-- **A polynomial is known from its values at real points.** -/
public theorem eq_of_value {p q : MvPolynomial (Fin n) ℂ} (h : ∀ x, value p x = value q x) : p = q := by
  refine funext_set (fun _ => Set.range ((↑) : ℝ → ℂ)) (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) fun x hx => ?_
  choose y hy using fun i => hx i (Set.mem_univ i)
  have e : x = fun i => ((WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) i : ℂ) := funext fun i => (hy i).symm
  rw [e]; exact h _

/-- If no rotation that fixes the direction `a` changes `p`, then `p` takes the same value at points with the same length and the same coordinate `a`. -/
private theorem value_eq_of_fixed {a : Fin n} {p : MvPolynomial (Fin n) ℂ} (hp : ∀ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), R (EuclideanSpace.single a 1) = EuclideanSpace.single a 1 → rotate R p = p)
    {x y : EuclideanSpace ℝ (Fin n)} (h0 : x a = y a) (hn : ‖x‖ = ‖y‖) : value p x = value p y := by
  have fix : (ℝ ∙ (x - y))ᗮ.reflection (EuclideanSpace.single a 1) = EuclideanSpace.single a 1 :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by simp [EuclideanSpace.inner_single_right, h0]))
  rw [← Submodule.reflection_sub hn, ← value_rotate, hp _ fix]

/-- A polynomial whose derivative in the direction `a` is zero does not depend on the coordinate `a`. -/
private theorem value_eq_of_pderiv {a : Fin n} {p : MvPolynomial (Fin n) ℂ} (hp : pderiv a p = 0) {x y : EuclideanSpace ℝ (Fin n)} (h : ∀ i, i ≠ a → x i = y i) : value p x = value p y := by
  classical
  have z : ∀ s, coeff s p ≠ 0 → s a = 0 := by
    intro s hs
    by_contra ha
    have := coeff_pderiv (i := a) p (s - Finsupp.single a 1)
    rw [hp, coeff_zero, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ha))] at this
    have e : ((s - Finsupp.single a 1 : Fin n →₀ ℕ) a : ℂ) + 1 = s a := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; push_cast [Nat.one_le_iff_ne_zero.2 ha]; ring
    rw [e] at this
    exact hs (by simpa [ha] using this.symm)
  simp only [value, eval_eq']
  refine sum_congr rfl fun s hs => congrArg _ (prod_congr rfl fun i _ => ?_)
  by_cases hi : i = a
  · subst hi; simp [z s (mem_support_iff.1 hs)]
  · rw [h i hi]

/-- The squared length of the part orthogonal to the direction `a`. -/
private noncomputable def rest (a : Fin n) : MvPolynomial (Fin n) ℂ := sqLength n - X a ^ 2

private theorem pderiv_rest (a i : Fin n) : pderiv i (rest a) = if i = a then 0 else C 2 * X i := by
  by_cases h : i = a
  · subst h; simp [rest, sqLength, map_sum, pderiv_X, Pi.single_apply]
  · simp [rest, sqLength, map_sum, pderiv_X, Pi.single_apply, Ne.symm h, h]
    exact (map_ofNat C 2).symm

private theorem value_rest (a : Fin n) (x : EuclideanSpace ℝ (Fin n)) : value (rest a) x = ((‖x‖ ^ 2 - x a ^ 2 : ℝ) : ℂ) := by
  simp [rest, sqLength, value, EuclideanSpace.norm_sq_eq]

private theorem sq_le_norm_sq (a : Fin n) (x : EuclideanSpace ℝ (Fin n)) : x a ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have := single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => sq_nonneg _) (mem_univ a)
  simpa [Real.norm_eq_abs, sq_abs] using this

/-- **The Laplacian of a power of the squared length orthogonal to `a`** is not zero at a unit vector orthogonal to `a`. -/
private theorem value_laplacian_rest_pow (a b : Fin n) (hab : a ≠ b) (k : ℕ) : value (laplacian n (rest a ^ (k + 1))) (EuclideanSpace.single b 1) ≠ 0 := by
  have r1 : value (rest a) (EuclideanSpace.single b 1) = 1 := by rw [value_rest]; simp [Ne.symm hab]
  have term : ∀ i, value (pderiv i (pderiv i (rest a ^ (k + 1)))) (EuclideanSpace.single b 1) = if i = a then 0 else ((k : ℂ) + 1) * (4 * (k : ℂ) * (if i = b then 1 else 0) + 2) := by
    intro i
    simp only [pderiv_pow, pderiv_rest, Derivation.leibniz, smul_eq_mul]
    by_cases hi : i = a
    · subst hi; simp [value]
    · simp only [hi, if_false, Derivation.leibniz, smul_eq_mul, pderiv_X_self]
      simp only [value, map_mul, map_add, map_pow, map_natCast, eval_X, eval_C] at r1 ⊢
      rw [r1]
      by_cases hb : i = b
      · subst hb; simp; ring
      · simp [hb]
  have sl : value (laplacian n (rest a ^ (k + 1))) (EuclideanSpace.single b 1) = ∑ i, value (pderiv i (pderiv i (rest a ^ (k + 1)))) (EuclideanSpace.single b 1) := by
    simp [laplacian_apply, value, map_sum]
  rw [sl, sum_congr rfl fun i _ => term i]
  intro h
  have := congrArg Complex.re h
  rw [Complex.re_sum, Complex.zero_re] at this
  have pos : 0 < ∑ i, (if i = a then 0 else ((k : ℂ) + 1) * (4 * k * (if i = b then 1 else 0) + 2)).re := by
    refine sum_pos' (fun i _ => ?_) ⟨b, mem_univ _, ?_⟩
    · split_ifs <;> simp <;> positivity
    · simp [Ne.symm hab]; positivity
  linarith

/-- **A harmonic polynomial that no rotation about the direction `a` changes, and that is zero at `a`, is zero.** So such polynomials of a given degree form at most a line: the zonal harmonics. -/
public theorem eq_zero_of_fixed {a b : Fin n} (hab : a ≠ b) (d : ℕ) {p : MvPolynomial (Fin n) ℂ} (hp : p ∈ harmonic n d)
    (fixed : ∀ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), R (EuclideanSpace.single a 1) = EuclideanSpace.single a 1 → rotate R p = p)
    (zero : value p (EuclideanSpace.single a 1) = 0) : p = 0 := by
  induction d generalizing p with
  | zero =>
    rw [eq_C_of_degree_zero (mem_harmonic.1 hp).1] at zero ⊢
    simp [value] at zero; simp [zero]
  | succ d ih =>
    have hq : pderiv a p ∈ harmonic n d := by
      refine ⟨?_, LinearMap.mem_ker.2 ?_⟩
      · have := IsHomogeneous.pderiv (i := a) (mem_harmonic.1 hp).1; simpa using this
      · rw [laplacian_pderiv, (mem_harmonic.1 hp).2, map_zero]
    have pa : pderiv a p = 0 := by
      refine ih hq (fun R hR => ?_) ?_
      · have h := pderiv_rotate R a p
        rw [hR, sum_eq_single a (fun j _ hj => by simp [hj]) (by simp), fixed R hR] at h
        simp at h
        exact h.symm
      · have e := congrArg (fun q => value q (EuclideanSpace.single a 1)) (IsHomogeneous.sum_X_mul_pderiv (mem_harmonic.1 hp).1)
        simp only [value, map_sum, map_mul, eval_X, map_nsmul] at e zero ⊢
        rw [zero, smul_zero, sum_eq_single a (fun j _ hj => by simp [PiLp.single_apply, hj]) (by simp)] at e
        simpa using e
    have hom := (mem_harmonic.1 hp).1
    have key : ∀ x : EuclideanSpace ℝ (Fin n), value p x = ((√(‖x‖ ^ 2 - x a ^ 2) : ℝ) : ℂ) ^ (d + 1) * value p (EuclideanSpace.single b 1) := by
      intro x
      have e1 : value p x = value p (x a • EuclideanSpace.single a 1 + √(‖x‖ ^ 2 - x a ^ 2) • EuclideanSpace.single b 1) := by
        refine value_eq_of_fixed fixed (by simp [hab]) ?_
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, norm_smul, norm_smul, PiLp.norm_single, PiLp.norm_single,
          inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]
        simp [Ne.symm hab, Real.sq_sqrt (sub_nonneg.2 (sq_le_norm_sq a x))]
      have e2 : value p (x a • EuclideanSpace.single a 1 + √(‖x‖ ^ 2 - x a ^ 2) • EuclideanSpace.single b 1) = value p (√(‖x‖ ^ 2 - x a ^ 2) • EuclideanSpace.single b 1) :=
        value_eq_of_pderiv pa fun i hi => by simp [hi]
      rw [e1, e2, value_smul hom]
    have c0 : value p (EuclideanSpace.single b 1) = 0 := by
      obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' (d + 1)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
        have eqp : p = C (value p (EuclideanSpace.single b 1)) * rest a ^ (k + 1) := by
          refine eq_of_value fun x => ?_
          rw [key x, hj]
          have v : value (C (value p (EuclideanSpace.single b 1)) * rest a ^ (k + 1)) x = value p (EuclideanSpace.single b 1) * value (rest a) x ^ (k + 1) := by
            simp [value]
          rw [v, value_rest, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.2 (sq_le_norm_sq a x)), mul_comm]
        have hl := (mem_harmonic.1 hp).2
        rw [eqp, C_mul', map_smul] at hl
        have := congrArg (fun q => value q (EuclideanSpace.single b 1)) hl
        simp only [value, smul_eval, map_zero] at this
        exact (mul_eq_zero.1 this).resolve_right (value_laplacian_rest_pow a b hab k)
      · have h1 := value_eq_of_fixed fixed (x := EuclideanSpace.single b 1) (y := (-1 : ℝ) • EuclideanSpace.single b 1) (by simp [hab]) (by simp)
        rw [value_smul hom, hj, pow_succ, pow_mul] at h1
        norm_num at h1
        linear_combination h1 / 2
    exact eq_of_value fun x => by rw [key, c0]; simp [value]

/-- **A homogeneous polynomial that is zero on the unit sphere is zero.** -/
public theorem eq_zero_of_value_unit {d : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p.IsHomogeneous d) (hn : 0 < n) (h : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → value p x = 0) : p = 0 := by
  refine eq_of_value fun x => ?_
  rw [show value 0 x = 0 by simp [value]]
  by_cases hx : x = 0
  · have u := h (EuclideanSpace.single ⟨0, hn⟩ 1) (by simp)
    rw [hx, ← zero_smul ℝ (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)), value_smul hp, u, mul_zero]
  · have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    rw [show x = ‖x‖ • (‖x‖⁻¹ • x) by rw [smul_smul, mul_inv_cancel₀ hx', one_smul], value_smul hp, h _ (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx']), mul_zero]

/-- In at least two variables there are harmonic polynomials of every degree. -/
public theorem finrank_harmonic_pos (m d : ℕ) : 0 < Module.finrank ℂ (harmonic (m + 2) d) := by
  rcases d with _ | d
  · rw [finrank_harmonic_zero]; norm_num
  · rw [finrank_harmonic_succ]; have := Nat.choose_pos (show d ≤ m + d by omega); omega

/-- On the unit sphere the squared length is `1`. -/
public theorem value_sqLength (x : EuclideanSpace ℝ (Fin n)) : value (sqLength n) x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp [sqLength, value, EuclideanSpace.norm_sq_eq]

/-- In at least two variables the harmonic polynomials of each degree are not zero. -/
public theorem finrank_harmonic_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) (d : ℕ) : 0 < Module.finrank ℂ (harmonic n d) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact finrank_harmonic_pos m d

private theorem value_mul (p q : MvPolynomial (Fin n) ℂ) (x : EuclideanSpace ℝ (Fin n)) : value (p * q) x = value p x * value q x := by
  simp [value]

/-- **Harmonic polynomials of different degrees differ on the unit sphere**, unless both are zero. -/
public theorem eq_zero_of_value_unit_eq (hn : 0 < n) {i j : ℕ} (hij : i ≠ j) {p q : MvPolynomial (Fin n) ℂ} (hp : p ∈ harmonic n i) (hq : q ∈ harmonic n j)
    (h : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → value p x = value q x) : p = 0 ∧ q = 0 := by
  wlog hlt : i < j generalizing i j p q
  · have := this hij.symm hq hp (fun x hx => (h x hx).symm) (by omega)
    exact ⟨this.2, this.1⟩
  have both : q = 0 → p = 0 ∧ q = 0 := fun hq0 =>
    ⟨eq_zero_of_value_unit (mem_harmonic.1 hp).1 hn fun x hx => by rw [h x hx, hq0]; simp [value], hq0⟩
  obtain ⟨e, rfl⟩ : ∃ e, j = i + e := ⟨j - i, by omega⟩
  rcases Nat.even_or_odd e with ⟨f, rfl⟩ | ho
  · obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    refine both ?_
    have hr : (sqLength n ^ (g + 1) * p).IsHomogeneous (i + (g + 1 + (g + 1))) := by
      have := (isHomogeneous_sqLength.pow (g + 1)).mul (mem_harmonic.1 hp).1
      convert this using 1; ring
    have eq : q = sqLength n ^ (g + 1) * p := by
      refine sub_eq_zero.1 (eq_zero_of_value_unit ((mem_harmonic.1 hq).1.sub hr) hn fun x hx => ?_)
      have v1 : value (sqLength n ^ (g + 1)) x = 1 := by
        rw [show value (sqLength n ^ (g + 1)) x = value (sqLength n) x ^ (g + 1) by simp [value], value_sqLength, hx]; simp
      rw [show value (q - sqLength n ^ (g + 1) * p) x = value q x - value (sqLength n ^ (g + 1) * p) x by simp [value], value_mul, v1, one_mul, h x hx, sub_self]
    have hq' : q ∈ harmonic n (i + 2 * g + 2) := by convert hq using 2; ring
    have hm : q ∈ multiples n (i + 2 * g) :=
      ⟨sqLength n ^ g * p, by
        have := (isHomogeneous_sqLength.pow g).mul (mem_harmonic.1 hp).1
        rw [show 2 * g + i = i + 2 * g by ring] at this
        exact this, by rw [eq, LinearMap.mulLeft_apply, pow_succ]; ring⟩
    have := harmonic_inf_multiples (n := n) (i + 2 * g)
    rw [eq_bot_iff] at this
    exact (Submodule.mem_bot ℂ).1 (this ⟨hq', hm⟩)
  · have hv : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → value p x = 0 := fun x hx => by
      have h1 := h (-x) (by rw [norm_neg, hx])
      rw [show -x = (-1 : ℝ) • x by simp, value_smul (mem_harmonic.1 hp).1, value_smul (mem_harmonic.1 hq).1, ← h x hx, pow_add] at h1
      push_cast at h1
      rw [ho.neg_one_pow] at h1
      have hsq : ((-1 : ℂ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      linear_combination ((-1 : ℂ) ^ i / 2) * h1 - value p x * hsq
    exact ⟨eq_zero_of_value_unit (mem_harmonic.1 hp).1 hn hv,
      eq_zero_of_value_unit (mem_harmonic.1 hq).1 hn fun x hx => by rw [← h x hx, hv x hx]⟩

/-- **Two harmonic polynomials that the rotations about an axis fix are proportional.** -/
public theorem smul_eq_of_fixed {a b : Fin n} (hab : a ≠ b) {d : ℕ} {p q : MvPolynomial (Fin n) ℂ} (hp : p ∈ harmonic n d) (hq : q ∈ harmonic n d)
    (fp : ∀ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), R (EuclideanSpace.single a 1) = EuclideanSpace.single a 1 → rotate R p = p)
    (fq : ∀ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), R (EuclideanSpace.single a 1) = EuclideanSpace.single a 1 → rotate R q = q) :
    value q (EuclideanSpace.single a 1) • p = value p (EuclideanSpace.single a 1) • q := by
  have hs : value q (EuclideanSpace.single a 1) • p - value p (EuclideanSpace.single a 1) • q ∈ harmonic n d :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hp) (Submodule.smul_mem _ _ hq)
  exact sub_eq_zero.1 (eq_zero_of_fixed hab d hs (fun R hR => by rw [map_sub, map_smul, map_smul, fp R hR, fq R hR])
    (by simp [value, MvPolynomial.smul_eval]; ring))

/-- In one variable there is at most one harmonic polynomial of each degree, up to a factor. -/
public theorem finrank_harmonic_one_le (d : ℕ) : Module.finrank ℂ (harmonic 1 d) ≤ 1 := by
  calc Module.finrank ℂ (harmonic 1 d) ≤ Module.finrank ℂ (homogeneousSubmodule (Fin 1) ℂ d) := Submodule.finrank_mono inf_le_left
    _ = 1 := by rw [finrank_homogeneous]; simp

/-- **A higher degree does not have fewer harmonic polynomials**, as long as it has any, in any number of variables. -/
public theorem finrank_harmonic_le_of_lt (hn : 0 < n) {D l : ℕ} (hl : D < l) (pos : 0 < Module.finrank ℂ (harmonic n l)) :
    0 < Module.finrank ℂ (harmonic n (D + 1)) ∧ Module.finrank ℂ (harmonic n (D + 1)) ≤ Module.finrank ℂ (harmonic n l) := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    have z : ∀ e, Module.finrank ℂ (harmonic 1 (e + 2)) = 0 := fun e => by
      have := (harmonic_sup_multiples (n := 1) one_pos e).2
      simp only [finrank_homogeneous] at this
      simpa using this
    obtain rfl : l = 1 := by
      by_contra hne
      obtain ⟨e, rfl⟩ : ∃ e, l = e + 2 := ⟨l - 2, by omega⟩
      exact (z e ▸ pos).false
    obtain rfl : D = 0 := by omega
    exact ⟨pos, le_rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact ⟨finrank_harmonic_pos m _, finrank_harmonic_mono m hl⟩

end AISafetyAtlas.Learning.HarmonicPolynomials

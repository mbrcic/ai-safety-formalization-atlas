module

public import PaperLib.InformationTheory.Renyi.Entropy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Products of finitely many discrete laws, and entropy in a given base

Excerpt of PaperLib.InformationTheory.Entropy.SourceCoding: `PMF.pi`, the independent product of a
finite family of probability mass functions, and `InformationTheory.pmfEntropyBase` with its
additivity on products. The source-coding sections are left out.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace PMF

section SupportAndPi

variable {X : Type*}

universe u v in

/-- Independent product probability mass function on `∀ i, α i` with mass `∏ i, p i (f i)`. -/
def pi {ι : Type u} [Fintype ι] {α : ι → Type v} (p : ∀ i, PMF (α i)) : PMF (∀ i, α i) :=
  ⟨fun f ↦ ∏ i, p i (f i), ENNReal.summable.hasSum_iff.2 <| by
    have hfin : ∀ (n : ℕ) {β : Fin n → Type v} (q : ∀ i, PMF (β i)),
        ∑' f : ∀ i, β i, ∏ i, q i (f i) = 1 := by
      intro n; induction n with
      | zero => intro β q; rw [tsum_fintype]; simp
      | succ n ih =>
        intro β q; rw [← (Fin.consEquiv β).tsum_eq, ENNReal.tsum_prod']
        have hprod : ∀ (x : β 0) (g : ∀ j : Fin n, β j.succ),
            (∏ i : Fin (n + 1), q i (Fin.consEquiv β (x, g) i)) =
              q 0 x * ∏ j : Fin n, q j.succ (g j) := fun _ _ ↦ Fin.prod_univ_succ _
        simp_rw [hprod, ENNReal.tsum_mul_left, ih fun j ↦ q j.succ, mul_one, (q 0).tsum_coe]
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let ev : (∀ j : Fin (Fintype.card ι), α (e j)) ≃ ∀ i : ι, α i := Equiv.piCongrLeft α e
    rw [← ev.tsum_eq]
    have hcongr : ∀ g : ∀ j, α (e j), (∏ i, p i (ev g i)) = ∏ j, p (e j) (g j) := fun g ↦
      (e.prod_comp _).symm.trans (Finset.prod_congr rfl fun j _ ↦ by simp [ev])
    simp_rw [hcongr]
    exact hfin (Fintype.card ι) fun j ↦ p (e j)⟩

/-- Definitional unfolding of `PMF.pi`. -/
lemma pi_def {ι : Type*} [Fintype ι] {α : ι → Type*} (p : ∀ i, PMF (α i)) :
    (PMF.pi p : (∀ i, α i) → ℝ≥0∞) = fun f ↦ ∏ i, p i (f i) := rfl

/-- Pointwise evaluation of `PMF.pi p` at a tuple `f`. -/
@[simp, grind =] lemma pi_apply {ι : Type*} [Fintype ι] {α : ι → Type*}
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i) : PMF.pi p f = ∏ i, p i (f i) := rfl

/-- The support of `PMF.pi p` is the Cartesian product of the coordinate supports. -/
@[simp] lemma support_pi {ι : Type*} [Fintype ι] {α : ι → Type*} (p : ∀ i, PMF (α i)) :
    (PMF.pi p).support = Set.pi Set.univ fun i ↦ (p i).support := by
  ext f; simp [PMF.mem_support_iff, Finset.prod_eq_zero_iff]

end SupportAndPi

end PMF

namespace InformationTheory

/-! ### Base-$D$ Shannon entropy, expected codeword length, and Shannon ceiling lengths -/

section Definitions

variable {X : Type*}

/-- Base-$D$ discrete Shannon entropy $H_D(p) = H_{\mathbb{R}}(p) / \log D$ on finite `X`. -/
def pmfEntropyBase [Fintype X] (D : ℕ) (p : PMF X) : ℝ :=
  (∑ x : X, Real.negMulLog (p x).toReal) / Real.log D

/-- Definitional unfolding of `pmfEntropyBase`. -/
lemma pmfEntropyBase_def [Fintype X] (D : ℕ) (p : PMF X) :
    pmfEntropyBase D p = (∑ x : X, Real.negMulLog (p x).toReal) / Real.log D := rfl

end Definitions

/-! ### Product additivity and block-coding asymptotic optimality -/

section BlockCoding

private lemma negMulLog_prod_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ) :
    Real.negMulLog (∏ i ∈ s, u i) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, u j) * Real.negMulLog (u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Real.negMulLog_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have herase : (insert a s).erase i = insert a (s.erase i) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]; grind
    rw [herase, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring

/-- Product additivity of base-$D$ Shannon entropy across a finite indexed product `PMF.pi p`. -/
theorem pmfEntropyBase_pi {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (D : ℕ) (p : ∀ i, PMF (α i)) :
    pmfEntropyBase D (PMF.pi p) = ∑ i : ι, pmfEntropyBase D (p i) := by
  simp only [pmfEntropyBase_def, ← Finset.sum_div]; congr 1
  have hterm : ∀ f : ∀ i, α i, Real.negMulLog (PMF.pi p f).toReal =
      ∑ i, (∏ j ∈ Finset.univ.erase i, (p j (f j)).toReal) * Real.negMulLog (p i (f i)).toReal :=
    fun f ↦ by rw [PMF.pi_apply, ENNReal.toReal_prod, negMulLog_prod_finset]
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let eqv : (α i × ∀ j : {j // j ≠ i}, α j.val) ≃ ∀ j : ι, α j := (Equiv.piSplitAt i α).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hsplit : ∀ (x : α i) (g : ∀ j : {j // j ≠ i}, α j.val),
      (∏ j ∈ Finset.univ.erase i, (p j (eqv (x, g) j)).toReal) *
          Real.negMulLog (p i (eqv (x, g) i)).toReal =
        (∏ j : {j // j ≠ i}, (p j.val (g j)).toReal) * Real.negMulLog (p i x).toReal := by
    intro x g
    have hi : eqv (x, g) i = x := by simp [eqv]
    rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {j : ι // j ≠ i} :=
      { toFun := fun j ↦ ⟨j.val, (Finset.mem_erase.mp j.property).1⟩
        invFun := fun j ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [eqv, esub, j.property]
  simp_rw [hsplit, ← Finset.sum_mul]
  have hsum_rest :
      (∑ g : ∀ j : {j // j ≠ i}, α j.val, ∏ j : {j // j ≠ i}, (p j.val (g j)).toReal) = 1 := by
    have hpi_sub : ∀ g : ∀ j : {j // j ≠ i}, α j.val,
        ∏ j : {j // j ≠ i}, (p j.val (g j)).toReal =
          (PMF.pi (fun j : {j // j ≠ i} ↦ p j.val) g).toReal := fun g ↦ by
      rw [PMF.pi_apply, ENNReal.toReal_prod]
    simp_rw [hpi_sub]; exact (PMF.pi fun j : {j // j ≠ i} ↦ p j.val).sum_toReal_eq_one
  simp_rw [hsum_rest, one_mul]

end BlockCoding

end InformationTheory

end

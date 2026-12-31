module

public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Tactic

/-!
# The permanent in `n` steps

The permanent of an `n × n` matrix can be built one row at a time. The state after `k` rows is a number for each set of `k` columns; a step adds a row and
moves the number at `S` to the sets `S ∪ {j}`, multiplied by the entry at `j`. After `n` rows the number at the set of all columns is the permanent.

* `step_single` -- **the step of print, eq. (2.1)**: on the indicator of `S` it gives `∑ j ∉ S, a j` times the indicator of `S ∪ {j}`.
* `state_eq` -- the number at `T` after `k` rows is the sum, over the ways to give the first `k` rows distinct columns that fill `T`, of the products of
  the entries.
* `state_univ` -- **after `n` rows the number at all columns is the permanent.**

## Provenance

W. Wu, *Deduction-projection for the permanent*, a note of the Alignment Research Center (2026), §2: eq. (2.1), the claim
`per A = ⟨δ_[n], F_n ∘ ⋯ ∘ F_1(δ_∅)⟩` and the formula for `v_k(S)` as a sum over bijections from `[k]` to `S`. Here the entries are in any commutative semiring,
the columns any finite type, and the formula for `v_k` holds for any rows.
-/

namespace AISafetyAtlas.Learning.PermanentSteps

open Finset

variable {R : Type*} [CommSemiring R] {β : Type*} [Fintype β] [DecidableEq β]

/-- The step with the row `a`: the set `T` gets, for each `j ∈ T`, the entry `a j` times the number at `T` without `j`. -/
@[expose] public def step (a : β → R) (v : Finset β → R) (T : Finset β) : R := ∑ j ∈ T, a j * v (T.erase j)

/-- **Eq. (2.1).** On the indicator of `S` the step gives `∑ j ∉ S, a j` times the indicator of `S ∪ {j}`. -/
public theorem step_single (a : β → R) (S : Finset β) : step a (Pi.single S 1) = ∑ j ∈ Sᶜ, a j • Pi.single (insert j S) 1 := by
  funext T
  simp only [step, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, ← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_compl]
  constructor
  · rintro ⟨hj, rfl⟩
    exact ⟨notMem_erase j T, (insert_erase hj).symm⟩
  · rintro ⟨hj, rfl⟩
    exact ⟨mem_insert_self j S, erase_insert hj⟩

/-- The state after `k` rows, started at the indicator of the empty set; row `i` is `A i`. -/
@[expose] public def state (A : ℕ → β → R) : ℕ → Finset β → R
  | 0 => Pi.single ∅ 1
  | k + 1 => step (A k) (state A k)

omit [Fintype β] in
private theorem image_snoc {k : ℕ} (g : Fin k → β) (j : β) :
    univ.image (Fin.snoc g j : Fin (k + 1) → β) = insert j (univ.image g) := by
  apply coe_injective
  push_cast
  rw [Set.image_univ, Set.image_univ, Fin.range_snoc]

/-- The number at `T` after `k` rows is the sum, over the ways to give the rows `0, …, k - 1` distinct columns that fill `T`, of the products of the entries:
print's `v_k(S)` as a sum over bijections from `[k]` to `S`. -/
public theorem state_eq (A : ℕ → β → R) (k : ℕ) (T : Finset β) :
    state A k T = ∑ f : Fin k → β, if Function.Injective f ∧ univ.image f = T then ∏ i : Fin k, A i (f i) else 0 := by
  induction k generalizing T with
  | zero =>
    simp only [state, Pi.single_apply, univ_eq_empty, image_empty, Finset.prod_empty, Fintype.sum_unique]
    have : Function.Injective (default : Fin 0 → β) := fun a => a.elim0
    simp only [this, true_and, eq_comm]
  | succ k ih =>
    rw [state, step, ← (Fin.snocEquiv fun _ => β).sum_comp, Fintype.sum_prod_type]
    rw [← sum_subset (subset_univ T) fun j _ hj => ?_]
    · refine sum_congr rfl fun j hj => ?_
      rw [ih, mul_sum]
      refine sum_congr rfl fun g _ => ?_
      simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_injective_iff, image_snoc, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        Fin.val_castSucc, Fin.val_last]
      have e : ((Function.Injective g ∧ j ∉ Set.range g) ∧ insert j (univ.image g) = T) ↔ (Function.Injective g ∧ univ.image g = T.erase j) := by
        constructor
        · rintro ⟨⟨hg, hjg⟩, rfl⟩
          refine ⟨hg, (erase_insert ?_).symm⟩
          simpa using hjg
        · rintro ⟨hg, he⟩
          refine ⟨⟨hg, fun hr => ?_⟩, by rw [he, insert_erase hj]⟩
          obtain ⟨i, rfl⟩ := hr
          have : g i ∈ univ.image g := mem_image_of_mem g (mem_univ i)
          rw [he] at this
          exact notMem_erase _ _ this
      by_cases h : Function.Injective g ∧ univ.image g = T.erase j
      · rw [if_pos h, if_pos (e.2 h), mul_comm]
      · rw [if_neg h, if_neg (mt e.1 h), mul_zero]
    · refine sum_eq_zero fun g _ => ?_
      rw [if_neg]
      simp only [Fin.snocEquiv, Equiv.coe_fn_mk, image_snoc]
      rintro ⟨-, rfl⟩
      exact hj (mem_insert_self _ _)

/-- **The permanent in `n` steps.** After the `n` rows of `M`, the number at the set of all columns is the permanent of `M`: print's
`per A = ⟨δ_[n], F_n ∘ ⋯ ∘ F_1(δ_∅)⟩`. -/
public theorem state_univ {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    state (fun i j => if h : i < n then M ⟨i, h⟩ j else 0) n univ = M.permanent := by
  rw [state_eq, ← Matrix.permanent_transpose, Matrix.permanent]
  simp only [Matrix.transpose_apply, Fin.is_lt, dif_pos, Fin.eta]
  rw [← sum_filter]
  symm
  refine sum_bij (fun σ _ => ⇑σ) (fun σ _ => ?_) (fun σ _ τ _ h => DFunLike.coe_injective h) (fun f hf => ?_) (fun σ _ => rfl)
  · simp only [mem_filter, mem_univ, true_and]
    exact ⟨σ.injective, image_univ_of_surjective σ.surjective⟩
  · simp only [mem_filter, mem_univ, true_and] at hf
    exact ⟨Equiv.ofBijective f ⟨hf.1, Finite.injective_iff_surjective.1 hf.1⟩, mem_univ _, rfl⟩

end AISafetyAtlas.Learning.PermanentSteps

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.MachineLearning.PACLearning.DualVCDimension
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The weighted hypercube edge inequality

Excerpt of the upstream file of the same name; see `vendor/Cslib/PROVENANCE.md`.
-/

public section

open Finset

namespace Cslib.MachineLearning.PACLearning

variable {α ι : Type*}

/-! ### 1. Weighted hypercube min-edge shifting inequality -/

/-- Sum of `min (μ f) (μ (Function.update f i true))` across all undirected hypercube edges `(i, f)`
with `f i = false` (weighted analogue of the hypercube edge count in [Haussler1995]). -/
noncomputable def hypercubeEdgeMinSum [DecidableEq ι] [Fintype ι] (μ : (ι → Bool) → ℝ) : ℝ :=
  ∑ i : ι, ∑ f : ι → Bool,
    if f i = false then min (μ f) (μ (Function.update f i true)) else 0

/-- The edge-minimum sum counts each edge at its endpoint with coordinate `i` equal to `false`. -/
theorem hypercubeEdgeMinSum_eq_sum [DecidableEq ι] [Fintype ι] (μ : (ι → Bool) → ℝ) :
    hypercubeEdgeMinSum μ = ∑ i : ι, ∑ f : ι → Bool,
      if f i = false then min (μ f) (μ (Function.update f i true)) else 0 := by
  rw [hypercubeEdgeMinSum]

private theorem min_add_min_le_min_max_add_min_min (a₀ a₁ b₀ b₁ : ℝ) :
    min a₀ b₀ + min a₁ b₁ ≤ min (max a₀ a₁) (max b₀ b₁) + min (min a₀ a₁) (min b₀ b₁) := by
  grind

private theorem arrowCongr_update {κ β : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (g : ι → β) (j : ι) (b : β) :
    Equiv.arrowCongr e (Equiv.refl β) (Function.update g j b) =
      Function.update (Equiv.arrowCongr e (Equiv.refl β) g) (e j) b := by
  ext x
  by_cases hx : x = e j
  · subst hx
    simp [Equiv.arrowCongr]
  · have hxj : e.symm x ≠ j := fun h => hx (by rw [← h, Equiv.apply_symm_apply])
    simp [Equiv.arrowCongr, hx, hxj]

private theorem sum_fin_succ_bool {n : ℕ} (Φ : (Fin (n + 1) → Bool) → ℝ) :
    (∑ f : Fin (n + 1) → Bool, Φ f) =
      ∑ g : Fin n → Bool, (Φ (Fin.cons false g) + Φ (Fin.cons true g)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [sum_add_distrib]
  exact add_comm _ _

private theorem setShatters_cons_both {n : ℕ} {S : Set (Fin (n + 1) → Bool)} {W : Set (Fin n)}
    (hW : SetShatters {g | Fin.cons false g ∈ S ∧ Fin.cons true g ∈ S} W) :
    SetShatters S (insert 0 (Fin.succ '' W)) := by
  classical
  intro T hT
  obtain ⟨g, ⟨hg0, hg1⟩, hgT⟩ := hW (W ∩ Fin.succ ⁻¹' T) Set.inter_subset_left
  refine ⟨Fin.cons (decide ((0 : Fin (n + 1)) ∈ T)) g,
    by cases decide ((0 : Fin (n + 1)) ∈ T) <;> [exact hg0; exact hg1], Set.ext fun x => ?_⟩
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
  · simp
  · have hgi := congrArg (i ∈ ·) hgT
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
      Set.mem_image, Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right,
      Fin.cons_succ] at hgi ⊢
    refine ⟨fun ⟨hg, hi⟩ => (hgi.mp ⟨hg, hi⟩).2, fun hiT => ?_⟩
    have hiW : i ∈ W := by simpa [Fin.succ_ne_zero] using hT hiT
    exact ⟨(hgi.mpr ⟨hiW, hiT⟩).1, hiW⟩

private theorem sum_min_update_fin_le :
    ∀ {n d : ℕ} {μ : (Fin n → Bool) → ℝ},
      (∀ f, 0 ≤ μ f) →
      (∀ W : Finset (Fin n), SetShatters {f : Fin n → Bool | 0 < μ f} ↑W → W.card ≤ d) →
      hypercubeEdgeMinSum μ ≤ d * ∑ f : Fin n → Bool, μ f
  | 0, d, μ, hμ, _ => by
    rw [show hypercubeEdgeMinSum μ = 0 by simp [hypercubeEdgeMinSum]]
    exact mul_nonneg (Nat.cast_nonneg d) (sum_nonneg fun f _ => hμ f)
  | n + 1, d, μ, hμ, hsh => by
    let μ_max : (Fin n → Bool) → ℝ := fun g => max (μ (Fin.cons false g)) (μ (Fin.cons true g))
    let μ_min : (Fin n → Bool) → ℝ := fun g => min (μ (Fin.cons false g)) (μ (Fin.cons true g))
    have hmax_nonneg : ∀ g, 0 ≤ μ_max g := fun g => le_max_of_le_left (hμ _)
    have hmin_nonneg : ∀ g, 0 ≤ μ_min g := fun g => le_min (hμ _) (hμ _)
    have hsum_total : (∑ f : Fin (n + 1) → Bool, μ f) =
        (∑ g : Fin n → Bool, μ_max g) + ∑ g : Fin n → Bool, μ_min g := by
      rw [sum_fin_succ_bool, ← sum_add_distrib]
      exact sum_congr rfl fun g _ => (max_add_min _ _).symm
    have hstep : hypercubeEdgeMinSum μ ≤
        (∑ g : Fin n → Bool, μ_min g) +
          (hypercubeEdgeMinSum μ_max + hypercubeEdgeMinSum μ_min) := by
      rw [hypercubeEdgeMinSum, Fin.sum_univ_succ]
      refine add_le_add ?_ ?_
      · rw [sum_fin_succ_bool]
        exact (sum_congr rfl fun g _ => by
          simp only [Fin.cons_zero, Fin.update_cons_zero, ↓reduceIte, Bool.true_eq_false, add_zero,
            μ_min]).le
      · rw [hypercubeEdgeMinSum, hypercubeEdgeMinSum, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        rw [sum_fin_succ_bool, ← sum_add_distrib]
        refine sum_le_sum fun g _ => ?_
        simp only [Fin.cons_succ, ← Fin.cons_update]
        split_ifs with hgj
        · exact min_add_min_le_min_max_add_min_min _ _ _ _
        · simp
    have hsh_max : ∀ W : Finset (Fin n),
        SetShatters {g : Fin n → Bool | 0 < μ_max g} ↑W → W.card ≤ d := fun W hW =>
      (hW.superset (C' := Fin.tail '' {f : Fin (n + 1) → Bool | 0 < μ f}) fun g hg => by
        rcases lt_max_iff.mp (show 0 < μ_max g from hg) with hg0 | hg1
        · exact ⟨Fin.cons false g, hg0, by simp [Fin.tail_cons]⟩
        · exact ⟨Fin.cons true g, hg1, by simp [Fin.tail_cons]⟩).card_le_of_comp hsh
    have hsh_min : ∀ W : Finset (Fin n),
        SetShatters {g : Fin n → Bool | 0 < μ_min g} ↑W → W.card + 1 ≤ d := fun W hW => by
      have h0not : (0 : Fin (n + 1)) ∉ W.map (Fin.succEmb n) := by
        simp [Fin.succ_ne_zero]
      have hsh' : SetShatters {f : Fin (n + 1) → Bool | 0 < μ f}
          ↑(insert 0 (W.map (Fin.succEmb n))) := by
        rw [coe_insert, coe_map]
        exact setShatters_cons_both
          (hW.superset fun _ hg => lt_min_iff.mp (show 0 < μ_min _ from hg))
      simpa only [card_insert_of_notMem h0not, card_map] using hsh _ hsh'
    rcases d with _ | d
    · have hmin_zero : ∀ g : Fin n → Bool, μ_min g = 0 := fun g =>
        le_antisymm (not_lt.mp fun hpos => by
          have := hsh_min ∅ fun T hT =>
            ⟨g, hpos, by simp [Set.subset_empty_iff.mp (by simpa using hT)]⟩
          omega) (hmin_nonneg g)
      have ih_max := sum_min_update_fin_le (d := 0) hmax_nonneg hsh_max
      have he_min : hypercubeEdgeMinSum μ_min = 0 := by simp [hypercubeEdgeMinSum, hmin_zero]
      have hs_min : (∑ g : Fin n → Bool, μ_min g) = 0 := by simp [hmin_zero]
      push_cast at ih_max ⊢
      linarith [hstep]
    · have ih_max := sum_min_update_fin_le (d := d + 1) hmax_nonneg hsh_max
      have ih_min := sum_min_update_fin_le (d := d) hmin_nonneg fun W hW =>
        Nat.le_of_succ_le_succ (hsh_min W hW)
      push_cast at ih_max ⊢
      rw [hsum_total]
      linarith [hstep]

/-- **Weighted hypercube edge-density inequality** (a weighted coordinate-shifting strengthening of
the edge-density lemma in [Haussler1995]): if `μ : (ι → Bool) → ℝ` is nonnegative and its support
`{f | 0 < μ f}` shatters no finite set of more than `d` coordinates, then
`hypercubeEdgeMinSum μ ≤ d * ∑ f, μ f`. -/
theorem sum_min_update_le_mul_sum [DecidableEq ι] [Fintype ι] {d : ℕ} {μ : (ι → Bool) → ℝ}
    (hμ : ∀ f, 0 ≤ μ f)
    (hsh : ∀ W : Finset ι, SetShatters {f : ι → Bool | 0 < μ f} ↑W → W.card ≤ d) :
    hypercubeEdgeMinSum μ ≤ d * ∑ f : ι → Bool, μ f := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ef : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  let μ' : (Fin (Fintype.card ι) → Bool) → ℝ := fun g => μ (ef g)
  have hedge_eq : hypercubeEdgeMinSum μ' = hypercubeEdgeMinSum μ := by
    rw [hypercubeEdgeMinSum, hypercubeEdgeMinSum, ← e.sum_comp]
    refine sum_congr rfl fun j _ => ?_
    rw [← ef.sum_comp]
    refine sum_congr rfl fun g _ => ?_
    have hefg : (ef g) (e j) = g j := by simp [ef, Equiv.arrowCongr]
    simp only [μ', hefg]
    rw [show Function.update (ef g) (e j) true = ef (Function.update g j true) from
      (arrowCongr_update e g j true).symm]
  rw [← hedge_eq, ← ef.sum_comp μ]
  exact sum_min_update_fin_le (fun g => hμ (ef g)) fun W hW =>
    (hW.superset (C' := (fun f : ι → Bool => f ∘ e) '' {f : ι → Bool | 0 < μ f})
      fun g hg => ⟨ef g, hg, funext fun j => by simp [ef, Equiv.arrowCongr]⟩).card_le_of_comp hsh

end Cslib.MachineLearning.PACLearning

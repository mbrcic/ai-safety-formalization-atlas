module

public import PaperLib.Order.Extension.PreferenceContour
public import PaperLib.Compat.AffineMapMk
public import Mathlib.Geometry.Convex.ConvexSpace.Module

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The von Neumann–Morgenstern Expected Utility Theorem on Convex Spaces

This module formalizes the von Neumann–Morgenstern (and Herstein–Milnor) expected utility
representation theorem and strategic equivalence up to positive affine transformation on arbitrary
real convex spaces (`Convexity.ConvexSpace ℝ M`), together with the finite-support lottery
specialization on `Convexity.StdSimplex ℝ X`.

## Main declarations

- `GameTheory.IsIndependentPref`, `GameTheory.IsContinuousPref`, `GameTheory.IsVNMPreference`:
  the independence (substitution) axiom, the Archimedean continuity axiom, and the full
  von Neumann–Morgenstern preference axioms on a real convex space.
- `GameTheory.StrategicallyEquivalent`,
  `GameTheory.strategicallyEquivalent_iff_exists_pos_affine`: strategic equivalence of real-valued
  utility functions and its characterization by positive affine transformations for affine
  utilities.
- `GameTheory.isAffineMap_iff_map_convexCombPair`,
  `GameTheory.isAffineMap_stdSimplex_iff_eq_iConvexComb`: equivalence between full
  `Convexity.IsAffineMap ℝ`, binary mixture affinity, and expected-utility representation on
  `Convexity.StdSimplex ℝ X`.
- `GameTheory.isVNMPreference_of_representsPreference_of_isAffineMap`,
  `GameTheory.exists_utility_of_isVNMPreference`, `GameTheory.vnm_utility_theorem`,
  `GameTheory.vnm_utility_theorem_expect`, `GameTheory.vnm_utility_unique_pos_affine`:
  existence, expected-utility form, and positive-affine uniqueness of von Neumann–Morgenstern
  utility representations.
- `GameTheory.exists_nontrivial_isVNMPreference`,
  `GameTheory.exists_isPreferenceRel_not_isIndependentPref`: non-vacuity and sharpness witnesses
  on `Convexity.StdSimplex ℝ (Fin 2)`.

## References

* Michael Bowling, John D. Martin, David Abel, Will Dabney, *Settling the Reward Hypothesis*,
  arXiv:2212.10420 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace GameTheory

open Convexity Order

/-! ### Binary Mixtures, Axioms, and Strategic Equivalence -/

section Axioms

variable {M : Type*} [ConvexSpace ℝ M]

/-- The independence (substitution) axiom for a weak preference relation `R` on a real convex
space `M`: for all `A, B, C : M` and `p ∈ (0, 1)`, `R A B` holds iff the convex mixture
`p A + (1 - p) C` is weakly preferred to `p B + (1 - p) C`. -/
def IsIndependentPref (R : M → M → Prop) : Prop :=
  ∀ A B C : M, ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
    R A B ↔
      R (convexCombPair p (1 - p) hp0.le (sub_nonneg.mpr hp1.le) (add_sub_cancel p 1) A C)
        (convexCombPair p (1 - p) hp0.le (sub_nonneg.mpr hp1.le) (add_sub_cancel p 1) B C)

/-- Definitional unfolding of `GameTheory.IsIndependentPref`. -/
theorem isIndependentPref_def (R : M → M → Prop) :
    IsIndependentPref R =
      (∀ A B C : M, ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
        R A B ↔
          R (convexCombPair p (1 - p) hp0.le (sub_nonneg.mpr hp1.le) (add_sub_cancel p 1) A C)
            (convexCombPair p (1 - p) hp0.le (sub_nonneg.mpr hp1.le)
              (add_sub_cancel p 1) B C)) := by
  unfold IsIndependentPref; rfl

/-- Characterization of `GameTheory.IsIndependentPref`. -/
@[simp]
theorem isIndependentPref_iff {R : M → M → Prop} :
    IsIndependentPref R ↔
      ∀ A B C : M, ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
        R A B ↔
          R (convexCombPair p (1 - p) hp0.le (sub_nonneg.mpr hp1.le) (add_sub_cancel p 1) A C)
            (convexCombPair p (1 - p) hp0.le (sub_nonneg.mpr hp1.le) (add_sub_cancel p 1) B C) :=
  Iff.rfl

/-- The Archimedean continuity axiom for a weak preference relation `R` on a real convex space `M`:
whenever `R A B` and `R B C`, there exists `p ∈ [0, 1]` such that `p A + (1 - p) C` is indifferent
to `B`. -/
def IsContinuousPref (R : M → M → Prop) : Prop :=
  ∀ A B C : M, R A B → R B C →
    ∃ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      AntisymmRel R
        (convexCombPair p (1 - p) hp0 (sub_nonneg.mpr hp1) (add_sub_cancel p 1) A C) B

/-- Definitional unfolding of `GameTheory.IsContinuousPref`. -/
theorem isContinuousPref_def (R : M → M → Prop) :
    IsContinuousPref R =
      (∀ A B C : M, R A B → R B C →
        ∃ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
          AntisymmRel R
            (convexCombPair p (1 - p) hp0 (sub_nonneg.mpr hp1) (add_sub_cancel p 1) A C) B) := by
  unfold IsContinuousPref; rfl

/-- Characterization of `GameTheory.IsContinuousPref`. -/
@[simp]
theorem isContinuousPref_iff {R : M → M → Prop} :
    IsContinuousPref R ↔
      ∀ A B C : M, R A B → R B C →
        ∃ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
          AntisymmRel R
            (convexCombPair p (1 - p) hp0 (sub_nonneg.mpr hp1) (add_sub_cancel p 1) A C) B :=
  Iff.rfl

/-- A weak preference relation `R` on a real convex space `M` is a von Neumann–Morgenstern
preference relation if it is complete and transitive (`Order.IsPreferenceRel`), independent
(`IsIndependentPref`), and continuous (`IsContinuousPref`). -/
def IsVNMPreference (R : M → M → Prop) : Prop :=
  IsPreferenceRel R ∧ IsIndependentPref R ∧ IsContinuousPref R

/-- Definitional unfolding of `GameTheory.IsVNMPreference`. -/
theorem isVNMPreference_def (R : M → M → Prop) :
    IsVNMPreference R = (IsPreferenceRel R ∧ IsIndependentPref R ∧ IsContinuousPref R) := by
  unfold IsVNMPreference; rfl

/-- Characterization of `GameTheory.IsVNMPreference`. -/
@[simp]
theorem isVNMPreference_iff {R : M → M → Prop} :
    IsVNMPreference R ↔ IsPreferenceRel R ∧ IsIndependentPref R ∧ IsContinuousPref R :=
  Iff.rfl

/-- Extract completeness and transitivity from a vNM preference relation. -/
theorem IsVNMPreference.isPreferenceRel {R : M → M → Prop} (h : IsVNMPreference R) :
    IsPreferenceRel R :=
  h.1

/-- Extract the independence axiom from a vNM preference relation. -/
theorem IsVNMPreference.independent {R : M → M → Prop} (h : IsVNMPreference R) :
    IsIndependentPref R :=
  h.2.1

/-- Extract the continuity axiom from a vNM preference relation. -/
theorem IsVNMPreference.continuous {R : M → M → Prop} (h : IsVNMPreference R) :
    IsContinuousPref R :=
  h.2.2

end Axioms

section StrategicEquivalenceDef

variable {M : Type*}

/-- Two real-valued utility functions on `M` are strategically equivalent if they induce the same
weak ordering on all pairs of elements. -/
def StrategicallyEquivalent (u₁ u₂ : M → ℝ) : Prop :=
  ∀ A B : M, u₁ A ≤ u₁ B ↔ u₂ A ≤ u₂ B

/-- Definitional unfolding of `GameTheory.StrategicallyEquivalent`. -/
theorem strategicallyEquivalent_def (u₁ u₂ : M → ℝ) :
    StrategicallyEquivalent u₁ u₂ = (∀ A B : M, u₁ A ≤ u₁ B ↔ u₂ A ≤ u₂ B) := by
  unfold StrategicallyEquivalent; rfl

/-- Characterization of `GameTheory.StrategicallyEquivalent`. -/
@[simp]
theorem strategicallyEquivalent_iff {u₁ u₂ : M → ℝ} :
    StrategicallyEquivalent u₁ u₂ ↔ ∀ A B : M, u₁ A ≤ u₁ B ↔ u₂ A ≤ u₂ B :=
  Iff.rfl

/-- Strategic equivalence is reflexive. -/
theorem StrategicallyEquivalent.refl (u : M → ℝ) : StrategicallyEquivalent u u :=
  fun _ _ ↦ Iff.rfl

/-- Strategic equivalence is symmetric. -/
theorem StrategicallyEquivalent.symm {u₁ u₂ : M → ℝ} (h : StrategicallyEquivalent u₁ u₂) :
    StrategicallyEquivalent u₂ u₁ :=
  fun A B ↦ (h A B).symm

/-- Strategic equivalence is transitive. -/
theorem StrategicallyEquivalent.trans {u₁ u₂ u₃ : M → ℝ}
    (h₁₂ : StrategicallyEquivalent u₁ u₂) (h₂₃ : StrategicallyEquivalent u₂ u₃) :
    StrategicallyEquivalent u₁ u₃ :=
  fun A B ↦ (h₁₂ A B).trans (h₂₃ A B)

/-- Strategically equivalent utilities assign equal values to the same pairs. -/
theorem StrategicallyEquivalent.eq_iff {u₁ u₂ : M → ℝ}
    (h : StrategicallyEquivalent u₁ u₂) (A B : M) :
    u₁ A = u₁ B ↔ u₂ A = u₂ B := by
  rw [le_antisymm_iff, le_antisymm_iff, h A B, h B A]

/-- Strategically equivalent utilities induce the same strict inequalities. -/
theorem StrategicallyEquivalent.lt_iff {u₁ u₂ : M → ℝ}
    (h : StrategicallyEquivalent u₁ u₂) (A B : M) :
    u₁ A < u₁ B ↔ u₂ A < u₂ B := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, h A B, h B A]

end StrategicEquivalenceDef

/-! ### Binary Mixture Affinity and Expected-Utility Characterization -/

section AffineChar

variable {M X : Type*} [ConvexSpace ℝ M]

private noncomputable def pairMix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : M) : M :=
  convexCombPair p (1 - p) hp0 (sub_nonneg.mpr hp1) (add_sub_cancel p 1) A B

private lemma pairMix_zero (A B : M) : pairMix 0 le_rfl zero_le_one A B = B := by
  simp [pairMix]

private lemma pairMix_one (A B : M) : pairMix 1 zero_le_one le_rfl A B = A := by
  simp [pairMix]

private lemma pairMix_same (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : M) :
    pairMix p hp0 hp1 A A = A := by
  simp [pairMix]

private lemma pairMix_comm (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : M) :
    pairMix p hp0 hp1 A B = pairMix (1 - p) (sub_nonneg.mpr hp1) (by linarith) B A := by
  unfold pairMix
  rw [convexCombPair_symm]
  congr 1
  ring

private lemma pairMix_weight_congr {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h : p = q) (A B : M) :
    pairMix p hp0 hp1 A B = pairMix q hq0 hq1 A B := by
  subst h
  rfl

private lemma pairMix_pairMix_eq {r a b c : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hc : c = r * a + (1 - r) * b) (H L : M) :
    pairMix r hr0 hr1 (pairMix a ha0 ha1 H L) (pairMix b hb0 hb1 H L) =
      pairMix c hc0 hc1 H L := by
  unfold pairMix
  have h1 : convexCombPair a (1 - a) ha0 (sub_nonneg.mpr ha1) (add_sub_cancel a 1) H L =
      (StdSimplex.duple H L ha0 (sub_nonneg.mpr ha1) (add_sub_cancel a 1)).sConvexComb := rfl
  have h2 : convexCombPair b (1 - b) hb0 (sub_nonneg.mpr hb1) (add_sub_cancel b 1) H L =
      (StdSimplex.duple H L hb0 (sub_nonneg.mpr hb1) (add_sub_cancel b 1)).sConvexComb := rfl
  rw [h1, h2, ← iConvexComb_id, ← iConvexComb_id, convexCombPair_iConvexComb_iConvexComb]
  simp only [StdSimplex.map_id, convexCombPair]
  congr 1
  ext x
  classical
  simp only [StdSimplex.weights_sConvexComb, StdSimplex.weights_duple]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp only [StdSimplex.weights_duple, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  rw [hc]
  split_ifs <;> ring

private lemma pairMix_right_eq {r p q : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : q = r + (1 - r) * p) (H L : M) :
    pairMix r hr0 hr1 H (pairMix p hp0 hp1 H L) = pairMix q hq0 hq1 H L := by
  have h0 := pairMix_pairMix_eq hr0 hr1 zero_le_one le_rfl hp0 hp1 hq0 hq1 (by linarith) H L
  rwa [pairMix_one] at h0

private lemma stdSimplex_sConvexComb_pairMix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s₁ s₂ : StdSimplex ℝ M) :
    (pairMix p hp0 hp1 s₁ s₂).sConvexComb = pairMix p hp0 hp1 s₁.sConvexComb s₂.sConvexComb := by
  unfold pairMix
  exact sConvexComb_convexCombPair p (1 - p) hp0 (sub_nonneg.mpr hp1) (add_sub_cancel p 1) s₁ s₂

private lemma stdSimplex_weights_pairMix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s₁ s₂ : StdSimplex ℝ X) (x : X) :
    (pairMix p hp0 hp1 s₁ s₂).weights x = p * s₁.weights x + (1 - p) * s₂.weights x := by
  unfold pairMix convexCombPair
  classical
  rw [StdSimplex.weights_sConvexComb, StdSimplex.weights_duple]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

private lemma map_sConvexComb_of_pairMix {u : M → ℝ}
    (hu : ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : M),
      u (pairMix p hp0 hp1 A B) = p * u A + (1 - p) * u B) :
    ∀ n : ℕ, ∀ s : StdSimplex ℝ M, s.weights.support.card = n →
      u s.sConvexComb = (s.map u).sConvexComb := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    classical
    intro s hcard
    have hne : s.weights.support.Nonempty := s.support_weights_nonempty
    obtain ⟨x, hx⟩ := hne
    by_cases hsingle : s.weights.support = {x}
    · have hs : s = StdSimplex.single x := StdSimplex.support_weights_eq_singleton.mp hsingle
      subst hs
      simp
    · have hcard_gt : 1 < s.weights.support.card := by
        refine Finset.one_lt_card.mpr ?_
        by_contra hle
        push Not at hle
        apply hsingle
        ext y
        simp only [Finset.mem_singleton]
        exact ⟨fun hy ↦ hle y hy x hx, fun hy ↦ hy ▸ hx⟩
      have hp0 : 0 < s.weights x :=
        lt_of_le_of_ne (s.weights_nonneg x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
      have hp1 : s.weights x < 1 := by
        obtain ⟨y, hy, hxy⟩ := Finset.exists_mem_ne hcard_gt x
        have hy0 : 0 < s.weights y :=
          lt_of_le_of_ne (s.weights_nonneg y) (Ne.symm (Finsupp.mem_support_iff.mp hy))
        have hpair : s.weights x + s.weights y ≤ s.weights.sum (fun _ r ↦ r) := by
          have hsub : ({x, y} : Finset M) ⊆ s.weights.support := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ ↦ s.weights_nonneg z)
          rwa [Finset.sum_pair hxy.symm] at hle
        linarith [s.total]
      let p : ℝ := s.weights x
      have h1p : 0 < 1 - p := sub_pos.mpr hp1
      have h1p_ne : 1 - p ≠ 0 := h1p.ne'
      let w' : M →₀ ℝ := (1 - p)⁻¹ • (s.weights - Finsupp.single x p)
      have hw'_apply : ∀ z : M, w' z = if z = x then 0 else (1 - p)⁻¹ * s.weights z := by
        intro z
        by_cases hzx : z = x
        · subst hzx
          simp [w', p]
        · simp [w', hzx]
      have hw'_nonneg : 0 ≤ w' := by
        intro z
        change 0 ≤ w' z
        rw [hw'_apply]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (inv_nonneg.mpr h1p.le) (s.weights_nonneg z)
      have hw'_sum : w'.sum (fun _ r ↦ r) = 1 := by
        dsimp [w']
        rw [Finsupp.sum_smul_index (fun _ ↦ rfl), ← Finsupp.mul_sum]
        rw [Finsupp.sum_sub_index (fun _ _ _ ↦ by ring)]
        rw [s.total, Finsupp.sum_single_index rfl]
        exact inv_mul_cancel₀ h1p_ne
      let s' : StdSimplex ℝ M := ⟨w', hw'_nonneg, hw'_sum⟩
      have hs'_supp : s'.weights.support = s.weights.support.erase x := by
        ext z
        simp only [Finsupp.mem_support_iff, Finset.mem_erase, s']
        rw [hw'_apply]
        split_ifs with hzx
        · simp [hzx]
        · simp [hzx, inv_ne_zero h1p_ne]
      have hcard' : s'.weights.support.card < n := by
        rw [hs'_supp, Finset.card_erase_of_mem hx, hcard]
        exact Nat.sub_lt (by omega) Nat.one_pos
      have hs_eq : s = pairMix p hp0.le hp1.le (StdSimplex.single x) s' := by
        ext z
        rw [stdSimplex_weights_pairMix hp0.le hp1.le]
        simp only [StdSimplex.weights_single, Finsupp.single_apply, s']
        rw [hw'_apply]
        by_cases hzx : z = x
        · subst hzx
          simp
        · simp only [hzx, Ne.symm hzx, ↓reduceIte, mul_zero, zero_add]
          exact (mul_inv_cancel_left₀ h1p_ne (s.weights z)).symm
      have hcomb_eq : s.sConvexComb = pairMix p hp0.le hp1.le x s'.sConvexComb := by
        conv_lhs => rw [hs_eq]
        rw [stdSimplex_sConvexComb_pairMix hp0.le hp1.le, sConvexComb_single]
      have hmap_eq : (s.map u).sConvexComb =
          p * u x + (1 - p) * (s'.map u).sConvexComb := by
        have hstep : s.map u =
            pairMix p hp0.le hp1.le (StdSimplex.single (u x)) (s'.map u) := by
          conv_lhs => rw [hs_eq]
          unfold pairMix
          rw [(StdSimplex.isAffineMap_map ℝ u).map_convexCombPair, StdSimplex.map_single]
        rw [hstep, stdSimplex_sConvexComb_pairMix hp0.le hp1.le, sConvexComb_single]
        unfold pairMix
        rw [convexCombPair_eq_sum]
        rfl
      rw [hcomb_eq, hu p hp0.le hp1.le x s'.sConvexComb,
        ih s'.weights.support.card hcard' s' rfl, hmap_eq]

/-- A real-valued function on a real convex space `M` is affine (`Convexity.IsAffineMap ℝ`) if and
only if it preserves all binary convex mixtures. -/
theorem isAffineMap_iff_map_convexCombPair {u : M → ℝ} :
    IsAffineMap ℝ u ↔
      ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : M),
        u (convexCombPair p (1 - p) hp0 (sub_nonneg.mpr hp1) (add_sub_cancel p 1) A B) =
          p * u A + (1 - p) * u B := by
  constructor
  · intro hu p hp0 hp1 A B
    simpa [convexCombPair_eq_sum, smul_eq_mul] using
      hu.map_convexCombPair hp0 (sub_nonneg.mpr hp1) (add_sub_cancel p 1) A B
  · intro hu
    exact ⟨fun s ↦ map_sConvexComb_of_pairMix hu s.weights.support.card s rfl⟩

/-- A real-valued function on `Convexity.StdSimplex ℝ X` is affine if and only if it equals the
expectation of its values on Dirac point masses. -/
theorem isAffineMap_stdSimplex_iff_eq_iConvexComb {u : StdSimplex ℝ X → ℝ} :
    IsAffineMap ℝ u ↔
      ∀ A : StdSimplex ℝ X, u A = A.iConvexComb (fun x ↦ u (StdSimplex.single x)) := by
  constructor
  · intro hu A
    have hA : A.iConvexComb StdSimplex.single = A := by
      classical
      ext x
      rw [StdSimplex.weights_iConvexComb]
      simp [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
      exact Eq.symm
    conv_lhs => rw [← hA]
    exact hu.map_iConvexComb A StdSimplex.single
  · intro hu
    have hfun : u = StdSimplex.affineMapMk (R := ℝ) (fun x ↦ u (StdSimplex.single x)) := by
      funext A
      exact hu A
    rw [hfun]
    exact (StdSimplex.affineMapMk (R := ℝ) (fun x ↦ u (StdSimplex.single x))).isAffineMap

end AffineChar

/-! ### Strategic Equivalence up to Positive Affine Transformation -/

section StrategicEquivalenceThm

variable {M : Type*} [ConvexSpace ℝ M]

private lemma collinear_of_le_of_le {u₁ u₂ : M → ℝ}
    (hu₁ : IsAffineMap ℝ u₁) (hu₂ : IsAffineMap ℝ u₂)
    (hse : StrategicallyEquivalent u₁ u₂) {Y M₀ X : M}
    (hYM : u₂ Y ≤ u₂ M₀) (hMX : u₂ M₀ ≤ u₂ X) (hYX : u₂ Y < u₂ X) :
    (u₁ M₀ - u₁ Y) * (u₂ X - u₂ Y) = (u₂ M₀ - u₂ Y) * (u₁ X - u₁ Y) := by
  have hden : 0 < u₂ X - u₂ Y := sub_pos.mpr hYX
  have hden_ne : u₂ X - u₂ Y ≠ 0 := hden.ne'
  let c : ℝ := (u₂ M₀ - u₂ Y) / (u₂ X - u₂ Y)
  have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr hYM) hden.le
  have hc1 : c ≤ 1 := by
    rw [div_le_one hden]
    linarith
  let D : M := pairMix c hc0 hc1 X Y
  have hu₂D : u₂ D = u₂ M₀ := by
    dsimp only [D, pairMix]
    rw [isAffineMap_iff_map_convexCombPair.mp hu₂ c hc0 hc1 X Y]
    dsimp [c]
    field_simp [hden_ne]
    ring
  have hu₁D : u₁ D = u₁ M₀ := (hse.eq_iff D M₀).mpr hu₂D
  have hexp₁ : u₁ M₀ = c * u₁ X + (1 - c) * u₁ Y := by
    rw [← hu₁D]
    dsimp only [D, pairMix]
    exact isAffineMap_iff_map_convexCombPair.mp hu₁ c hc0 hc1 X Y
  have hmul : (u₁ M₀ - u₁ Y) * (u₂ X - u₂ Y) = c * (u₂ X - u₂ Y) * (u₁ X - u₁ Y) := by
    rw [hexp₁]
    ring
  have hc_mul : c * (u₂ X - u₂ Y) = u₂ M₀ - u₂ Y := div_mul_cancel₀ (u₂ M₀ - u₂ Y) hden_ne
  rw [hmul, hc_mul]

/-- Two affine utility functions `u₁, u₂ : M → ℝ` on a real convex space `M` are strategically
equivalent if and only if `u₁ = a + b * u₂` for some constants `a, b : ℝ` with `0 < b`. -/
theorem strategicallyEquivalent_iff_exists_pos_affine {u₁ u₂ : M → ℝ}
    (hu₁ : IsAffineMap ℝ u₁) (hu₂ : IsAffineMap ℝ u₂) :
    StrategicallyEquivalent u₁ u₂ ↔
      ∃ (a b : ℝ), 0 < b ∧ ∀ A : M, u₁ A = a + b * u₂ A := by
  constructor
  · intro hse
    by_cases hne : Nonempty M
    · obtain ⟨A₀⟩ := hne
      by_cases hconst : ∀ A : M, u₂ A = u₂ A₀
      · refine ⟨u₁ A₀ - u₂ A₀, 1, zero_lt_one, fun A ↦ ?_⟩
        have h₂ : u₂ A = u₂ A₀ := hconst A
        have h₁ : u₁ A = u₁ A₀ := (hse.eq_iff A A₀).mpr h₂
        linarith
      · push Not at hconst
        obtain ⟨A₁, hne₁⟩ := hconst
        have hLH : ∃ L H : M, u₂ L < u₂ H := by
          rcases lt_or_gt_of_ne hne₁ with hlt | hgt
          · exact ⟨A₁, A₀, hlt⟩
          · exact ⟨A₀, A₁, hgt⟩
        obtain ⟨L, H, h2LH⟩ := hLH
        have h1LH : u₁ L < u₁ H := (hse.lt_iff L H).mpr h2LH
        have hden2 : 0 < u₂ H - u₂ L := sub_pos.mpr h2LH
        have hden1 : 0 < u₁ H - u₁ L := sub_pos.mpr h1LH
        have hden2_ne : u₂ H - u₂ L ≠ 0 := hden2.ne'
        let b : ℝ := (u₁ H - u₁ L) / (u₂ H - u₂ L)
        let a : ℝ := u₁ L - b * u₂ L
        have hb : 0 < b := div_pos hden1 hden2
        refine ⟨a, b, hb, fun A ↦ ?_⟩
        have hcol : (u₁ A - u₁ L) * (u₂ H - u₂ L) = (u₂ A - u₂ L) * (u₁ H - u₁ L) := by
          rcases lt_or_ge (u₂ A) (u₂ L) with hAL | hLA
          · have h1 := collinear_of_le_of_le hu₁ hu₂ hse hAL.le h2LH.le (hAL.trans h2LH)
            linarith
          · rcases le_or_gt (u₂ A) (u₂ H) with hAH | hHA
            · exact collinear_of_le_of_le hu₁ hu₂ hse hLA hAH h2LH
            · have h1 := collinear_of_le_of_le hu₁ hu₂ hse h2LH.le hHA.le (h2LH.trans hHA)
              linarith
        dsimp [a, b]
        have hdiv : u₁ A - u₁ L = (u₁ H - u₁ L) / (u₂ H - u₂ L) * (u₂ A - u₂ L) := by
          rw [div_mul_eq_mul_div, eq_div_iff hden2_ne]
          linarith
        linarith
    · refine ⟨0, 1, zero_lt_one, fun A ↦ (hne ⟨A⟩).elim⟩
  · rintro ⟨a, b, hb, haff⟩ A B
    rw [haff A, haff B]
    constructor
    · intro hle
      exact le_of_mul_le_mul_left (by linarith) hb
    · intro hle
      have hmul : b * u₂ A ≤ b * u₂ B := mul_le_mul_of_nonneg_left hle hb.le
      linarith

end StrategicEquivalenceThm

/-! ### The von Neumann–Morgenstern Utility Theorem -/

section VNMTheorem

variable {M X : Type*} [ConvexSpace ℝ M]

/-- Reverse direction of the vNM Utility Theorem: any preference relation on a real convex space
represented by an affine utility function satisfies the vNM axioms. -/
theorem isVNMPreference_of_representsPreference_of_isAffineMap
    {R : M → M → Prop} {u : M → ℝ}
    (hrep : RepresentsPreference R u) (hu : IsAffineMap ℝ u) :
    IsVNMPreference R := by
  have hu_pair := isAffineMap_iff_map_convexCombPair.mp hu
  refine ⟨hrep.isPreferenceRel, ?_, ?_⟩
  · intro A B C p hp0 hp1
    rw [hrep A B, hrep, hu_pair p hp0.le hp1.le A C, hu_pair p hp0.le hp1.le B C]
    constructor
    · intro hle
      have hmul : p * u B ≤ p * u A := mul_le_mul_of_nonneg_left hle hp0.le
      linarith
    · intro hle
      exact le_of_mul_le_mul_left (by linarith) hp0
  · intro A B C hAB hBC
    rw [hrep] at hAB hBC
    by_cases hAC : u A = u C
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      rw [hrep.antisymmRel_iff, hu_pair 0 le_rfl zero_le_one A C]
      linarith
    · have hlt : u C < u A := lt_of_le_of_ne (hBC.trans hAB) (Ne.symm hAC)
      have hden : 0 < u A - u C := sub_pos.mpr hlt
      have hden_ne : u A - u C ≠ 0 := hden.ne'
      let p : ℝ := (u B - u C) / (u A - u C)
      have hp0 : 0 ≤ p := div_nonneg (sub_nonneg.mpr hBC) hden.le
      have hp1 : p ≤ 1 := by
        rw [div_le_one hden]
        linarith
      refine ⟨p, hp0, hp1, ?_⟩
      rw [hrep.antisymmRel_iff, hu_pair p hp0 hp1 A C]
      dsimp [p]
      field_simp [hden_ne]
      ring

omit [ConvexSpace ℝ M] in
private lemma rel_iff_of_antisymmRel {R : M → M → Prop} (hR : IsPreferenceRel R)
    {A₁ A₂ B₁ B₂ : M} (hA : AntisymmRel R A₁ A₂) (hB : AntisymmRel R B₁ B₂) :
    R A₁ B₁ ↔ R A₂ B₂ :=
  ⟨fun h ↦ hR.trans hA.2 (hR.trans h hB.1), fun h ↦ hR.trans hA.1 (hR.trans h hB.2)⟩

private lemma rel_pairMix_left_iff {R : M → M → Prop} (hIndep : IsIndependentPref R)
    {A B C : M} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    R A B ↔ R (pairMix p hp0.le hp1.le C A) (pairMix p hp0.le hp1.le C B) := by
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : 1 - p < 1 := by linarith
  rw [pairMix_comm p hp0.le hp1.le C A, pairMix_comm p hp0.le hp1.le C B]
  exact hIndep A B C (1 - p) hq0 hq1

private lemma rel_pairMix_right {R : M → M → Prop} (hR : IsPreferenceRel R)
    (hIndep : IsIndependentPref R) {A B C : M} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hAB : R A B) : R (pairMix p hp0 hp1 A C) (pairMix p hp0 hp1 B C) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · rw [pairMix_zero, pairMix_zero]; exact hR.refl C
  · rcases eq_or_lt_of_le hp1 with rfl | hp1'
    · rw [pairMix_one, pairMix_one]; exact hAB
    · exact (hIndep A B C p hp0' hp1').mp hAB

private lemma rel_pairMix_left {R : M → M → Prop} (hR : IsPreferenceRel R)
    (hIndep : IsIndependentPref R) {A B C : M} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hAB : R A B) : R (pairMix p hp0 hp1 C A) (pairMix p hp0 hp1 C B) := by
  rw [pairMix_comm p hp0 hp1 C A, pairMix_comm p hp0 hp1 C B]
  exact rel_pairMix_right hR hIndep (sub_nonneg.mpr hp1) (by linarith) hAB

private lemma rel_pairMix {R : M → M → Prop} (hR : IsPreferenceRel R)
    (hIndep : IsIndependentPref R) {A₁ A₂ B₁ B₂ : M} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h1 : R A₁ B₁) (h2 : R A₂ B₂) :
    R (pairMix p hp0 hp1 A₁ A₂) (pairMix p hp0 hp1 B₁ B₂) :=
  hR.trans (rel_pairMix_right hR hIndep hp0 hp1 h1) (rel_pairMix_left hR hIndep hp0 hp1 h2)

private lemma antisymmRel_pairMix {R : M → M → Prop} (hR : IsPreferenceRel R)
    (hIndep : IsIndependentPref R) {A₁ A₂ B₁ B₂ : M} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h1 : AntisymmRel R A₁ B₁) (h2 : AntisymmRel R A₂ B₂) :
    AntisymmRel R (pairMix p hp0 hp1 A₁ A₂) (pairMix p hp0 hp1 B₁ B₂) :=
  ⟨rel_pairMix hR hIndep hp0 hp1 h1.1 h2.1, rel_pairMix hR hIndep hp0 hp1 h1.2 h2.2⟩

private lemma strictPart_top_pairMix {R : M → M → Prop} (hIndep : IsIndependentPref R)
    {H L : M} (hHL : StrictPart R H L) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    StrictPart R H (pairMix p hp0 hp1.le H L) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · rwa [pairMix_zero]
  · rw [strictPart_iff] at hHL ⊢
    have h1 : R (pairMix p hp0'.le hp1.le H H) (pairMix p hp0'.le hp1.le H L) :=
      (rel_pairMix_left_iff hIndep hp0' hp1).mp hHL.1
    have h2 : ¬ R (pairMix p hp0'.le hp1.le H L) (pairMix p hp0'.le hp1.le H H) :=
      fun h ↦ hHL.2 ((rel_pairMix_left_iff hIndep hp0' hp1).mpr h)
    rw [pairMix_same] at h1 h2
    exact ⟨h1, h2⟩

private lemma strictPart_pairMix_bot {R : M → M → Prop} (hIndep : IsIndependentPref R)
    {H L : M} (hHL : StrictPart R H L) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    StrictPart R (pairMix p hp0.le hp1 H L) L := by
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · rwa [pairMix_one]
  · rw [strictPart_iff] at hHL ⊢
    have hi := hIndep H L L p hp0 hp1'
    have hi' := hIndep L H L p hp0 hp1'
    have h1 : R (pairMix p hp0.le hp1'.le H L) (pairMix p hp0.le hp1'.le L L) := hi.mp hHL.1
    have h2 : ¬ R (pairMix p hp0.le hp1'.le L L) (pairMix p hp0.le hp1'.le H L) :=
      fun h ↦ hHL.2 (hi'.mpr h)
    rw [pairMix_same] at h1 h2
    exact ⟨h1, h2⟩

private lemma strictPart_pairMix_of_lt {R : M → M → Prop} (hIndep : IsIndependentPref R)
    {H L : M} (hHL : StrictPart R H L) {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    StrictPart R (pairMix q (hp0.trans hpq.le) hq1 H L)
      (pairMix p hp0 (hpq.le.trans hq1) H L) := by
  have hp1 : p < 1 := lt_of_lt_of_le hpq hq1
  have hHp := strictPart_top_pairMix hIndep hHL hp0 hp1
  have hden : 0 < 1 - p := sub_pos.mpr hp1
  have hden_ne : 1 - p ≠ 0 := hden.ne'
  let r : ℝ := (q - p) / (1 - p)
  have hr0 : 0 < r := div_pos (sub_pos.mpr hpq) hden
  have hr1 : r ≤ 1 := by rw [div_le_one hden]; linarith
  have hmix_eq : pairMix r hr0.le hr1 H (pairMix p hp0 hp1.le H L) =
      pairMix q (hp0.trans hpq.le) hq1 H L := by
    apply pairMix_right_eq hr0.le hr1 hp0 hp1.le (hp0.trans hpq.le) hq1
    dsimp [r]
    field_simp [hden_ne]
    ring
  rw [← hmix_eq]
  exact strictPart_pairMix_bot hIndep hHp hr0 hr1

private lemma rel_pairMix_iff_le {R : M → M → Prop} (hR : IsPreferenceRel R)
    (hIndep : IsIndependentPref R) {H L : M} (hHL : StrictPart R H L) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    R (pairMix p hp0 hp1 H L) (pairMix q hq0 hq1 H L) ↔ q ≤ p := by
  constructor
  · intro h
    by_contra hnot
    exact (strictPart_pairMix_of_lt hIndep hHL hp0 (lt_of_not_ge hnot) hq1).2 h
  · intro hqp
    rcases eq_or_lt_of_le hqp with rfl | hlt
    · rw [pairMix_weight_congr hp0 hp1 hq0 hq1 rfl H L]; exact hR.refl _
    · exact (strictPart_pairMix_of_lt hIndep hHL hq0 hlt hp1).1

private lemma antisymmRel_pairMix_iff_eq {R : M → M → Prop} (hR : IsPreferenceRel R)
    (hIndep : IsIndependentPref R) {H L : M} (hHL : StrictPart R H L) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    AntisymmRel R (pairMix p hp0 hp1 H L) (pairMix q hq0 hq1 H L) ↔ p = q := by
  rw [AntisymmRel, rel_pairMix_iff_le hR hIndep hHL hp0 hp1 hq0 hq1,
    rel_pairMix_iff_le hR hIndep hHL hq0 hq1 hp0 hp1]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

private noncomputable def intervalCoord (R : M → M → Prop) (H L X : M) : ℝ :=
  Classical.epsilon fun p ↦
    ∃ (hp0 : 0 ≤ p) (hp1 : p ≤ 1), AntisymmRel R (pairMix p hp0 hp1 H L) X

private lemma intervalCoord_spec {R : M → M → Prop} (hCont : IsContinuousPref R)
    {H L X : M} (hHX : R H X) (hXL : R X L) :
    ∃ (hp0 : 0 ≤ intervalCoord R H L X) (hp1 : intervalCoord R H L X ≤ 1),
      AntisymmRel R (pairMix (intervalCoord R H L X) hp0 hp1 H L) X :=
  Classical.epsilon_spec (hCont H X L hHX hXL)

private lemma intervalCoord_eq_of_antisymmRel {R : M → M → Prop}
    (hR : IsPreferenceRel R) (hIndep : IsIndependentPref R) (hCont : IsContinuousPref R)
    {H L X : M} (hHL : StrictPart R H L) (hHX : R H X) (hXL : R X L)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : AntisymmRel R (pairMix p hp0 hp1 H L) X) :
    intervalCoord R H L X = p := by
  obtain ⟨hw0, hw1, hw⟩ := intervalCoord_spec hCont hHX hXL
  exact (antisymmRel_pairMix_iff_eq hR hIndep hHL hw0 hw1 hp0 hp1).mp
    (hR.antisymmRel_trans hw hp.symm)

private lemma rel_iff_intervalCoord_le {R : M → M → Prop}
    (hR : IsPreferenceRel R) (hIndep : IsIndependentPref R) (hCont : IsContinuousPref R)
    {H L X Y : M} (hHL : StrictPart R H L)
    (hHX : R H X) (hXL : R X L) (hHY : R H Y) (hYL : R Y L) :
    R X Y ↔ intervalCoord R H L Y ≤ intervalCoord R H L X := by
  obtain ⟨hX0, hX1, hwX⟩ := intervalCoord_spec hCont hHX hXL
  obtain ⟨hY0, hY1, hwY⟩ := intervalCoord_spec hCont hHY hYL
  rw [← rel_iff_of_antisymmRel hR hwX hwY]
  exact rel_pairMix_iff_le hR hIndep hHL hX0 hX1 hY0 hY1

private lemma strictPart_iff_intervalCoord_lt {R : M → M → Prop}
    (hR : IsPreferenceRel R) (hIndep : IsIndependentPref R) (hCont : IsContinuousPref R)
    {H L X Y : M} (hHL : StrictPart R H L)
    (hHX : R H X) (hXL : R X L) (hHY : R H Y) (hYL : R Y L) :
    StrictPart R X Y ↔ intervalCoord R H L Y < intervalCoord R H L X := by
  rw [strictPart_iff, rel_iff_intervalCoord_le hR hIndep hCont hHL hHX hXL hHY hYL,
    rel_iff_intervalCoord_le hR hIndep hCont hHL hHY hYL hHX hXL, ← lt_iff_le_not_ge]

private lemma rel_top_pairMix {R : M → M → Prop} (hR : IsPreferenceRel R)
    (hIndep : IsIndependentPref R) {H X Y : M} (hHX : R H X) (hHY : R H Y)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : R H (pairMix r hr0 hr1 X Y) := by
  have h1 := rel_pairMix hR hIndep hr0 hr1 hHX hHY
  rwa [pairMix_same] at h1

private lemma rel_pairMix_bot {R : M → M → Prop} (hR : IsPreferenceRel R)
    (hIndep : IsIndependentPref R) {L X Y : M} (hXL : R X L) (hYL : R Y L)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : R (pairMix r hr0 hr1 X Y) L := by
  have h1 := rel_pairMix hR hIndep hr0 hr1 hXL hYL
  rwa [pairMix_same] at h1

private lemma intervalCoord_pairMix {R : M → M → Prop}
    (hR : IsPreferenceRel R) (hIndep : IsIndependentPref R) (hCont : IsContinuousPref R)
    {H L X Y : M} (hHL : StrictPart R H L)
    (hHX : R H X) (hXL : R X L) (hHY : R H Y) (hYL : R Y L)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    intervalCoord R H L (pairMix r hr0 hr1 X Y) =
      r * intervalCoord R H L X + (1 - r) * intervalCoord R H L Y := by
  obtain ⟨hwX0, hwX1, hwX⟩ := intervalCoord_spec hCont hHX hXL
  obtain ⟨hwY0, hwY1, hwY⟩ := intervalCoord_spec hCont hHY hYL
  let c : ℝ := r * intervalCoord R H L X + (1 - r) * intervalCoord R H L Y
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg hr0 hwX0) (mul_nonneg (sub_nonneg.mpr hr1) hwY0)
  have hc1 : c ≤ 1 := by nlinarith
  have hind := antisymmRel_pairMix hR hIndep hr0 hr1 hwX hwY
  rw [pairMix_pairMix_eq hr0 hr1 hwX0 hwX1 hwY0 hwY1 hc0 hc1 rfl H L] at hind
  exact intervalCoord_eq_of_antisymmRel hR hIndep hCont hHL
    (rel_top_pairMix hR hIndep hHX hHY hr0 hr1)
    (rel_pairMix_bot hR hIndep hXL hYL hr0 hr1) hc0 hc1 hind

private lemma intervalCoord_subinterval {R : M → M → Prop}
    (hR : IsPreferenceRel R) (hIndep : IsIndependentPref R) (hCont : IsContinuousPref R)
    {H L H₁ L₁ Y : M} (hH₁L₁ : StrictPart R H₁ L₁)
    (hHH₁ : R H H₁) (hL₁L : R L₁ L) (hH₁Y : R H₁ Y) (hYL₁ : R Y L₁) :
    intervalCoord R H L Y =
      intervalCoord R H L L₁ +
        (intervalCoord R H L H₁ - intervalCoord R H L L₁) * intervalCoord R H₁ L₁ Y := by
  have hHL : StrictPart R H L :=
    hR.strictPart_of_rel_of_strictPart hHH₁ (hR.strictPart_of_strictPart_of_rel hH₁L₁ hL₁L)
  have hHL₁ : R H L₁ := hR.trans hHH₁ hH₁L₁.1
  have hH₁L : R H₁ L := hR.trans hH₁L₁.1 hL₁L
  have hHY : R H Y := hR.trans hHH₁ hH₁Y
  have hYL : R Y L := hR.trans hYL₁ hL₁L
  obtain ⟨ht0, ht1, hind⟩ := intervalCoord_spec hCont hH₁Y hYL₁
  obtain ⟨hwY0, hwY1, hwY⟩ := intervalCoord_spec hCont hHY hYL
  have hcongr : intervalCoord R H L (pairMix (intervalCoord R H₁ L₁ Y) ht0 ht1 H₁ L₁) =
      intervalCoord R H L Y :=
    intervalCoord_eq_of_antisymmRel hR hIndep hCont hHL
      (rel_top_pairMix hR hIndep hHH₁ hHL₁ ht0 ht1)
      (rel_pairMix_bot hR hIndep hH₁L hL₁L ht0 ht1) hwY0 hwY1
      (hR.antisymmRel_trans hwY hind.symm)
  have hmix := intervalCoord_pairMix hR hIndep hCont hHL hHH₁ hH₁L hHL₁ hL₁L ht0 ht1
  linarith

private noncomputable def maxElem (R : M → M → Prop) (A B : M) : M := by
  classical
  exact if R A B then A else B

private noncomputable def minElem (R : M → M → Prop) (A B : M) : M := by
  classical
  exact if R A B then B else A

section MaxMin
omit [ConvexSpace ℝ M]

private lemma rel_maxElem_left {R : M → M → Prop} (hR : IsPreferenceRel R) (A B : M) :
    R (maxElem R A B) A := by
  classical
  dsimp [maxElem]
  split_ifs with h
  · exact hR.refl A
  · exact (hR.complete A B).resolve_left h

private lemma rel_maxElem_right {R : M → M → Prop} (hR : IsPreferenceRel R) (A B : M) :
    R (maxElem R A B) B := by
  classical
  dsimp [maxElem]
  split_ifs with h
  · exact h
  · exact hR.refl B

private lemma rel_of_rel_maxElem {R : M → M → Prop} {H A B : M}
    (hHA : R H A) (hHB : R H B) : R H (maxElem R A B) := by
  classical
  dsimp [maxElem]
  split_ifs <;> assumption

private lemma rel_minElem_left {R : M → M → Prop} (hR : IsPreferenceRel R) (A B : M) :
    R A (minElem R A B) := by
  classical
  dsimp [minElem]
  split_ifs with h
  · exact h
  · exact hR.refl A

private lemma rel_minElem_right {R : M → M → Prop} (hR : IsPreferenceRel R) (A B : M) :
    R B (minElem R A B) := by
  classical
  dsimp [minElem]
  split_ifs with h
  · exact hR.refl B
  · exact (hR.complete A B).resolve_left h

private lemma rel_minElem_of_rel {R : M → M → Prop} {L A B : M}
    (hAL : R A L) (hBL : R B L) : R (minElem R A B) L := by
  classical
  dsimp [minElem]
  split_ifs <;> assumption

end MaxMin

private noncomputable def calibratedUtility (R : M → M → Prop) (H₀ L₀ X : M) : ℝ :=
  let H₁ := maxElem R H₀ X
  let L₁ := minElem R L₀ X
  (intervalCoord R H₁ L₁ X - intervalCoord R H₁ L₁ L₀) /
    (intervalCoord R H₁ L₁ H₀ - intervalCoord R H₁ L₁ L₀)

private lemma calibratedUtility_eq_on_interval {R : M → M → Prop}
    (hR : IsPreferenceRel R) (hIndep : IsIndependentPref R) (hCont : IsContinuousPref R)
    {H₀ L₀ H L X : M} (hH₀L₀ : StrictPart R H₀ L₀)
    (hHH₀ : R H H₀) (hL₀L : R L₀ L) (hHX : R H X) (hXL : R X L) :
    calibratedUtility R H₀ L₀ X =
      (intervalCoord R H L X - intervalCoord R H L L₀) /
        (intervalCoord R H L H₀ - intervalCoord R H L L₀) := by
  let H₁ := maxElem R H₀ X
  let L₁ := minElem R L₀ X
  have hH₁H₀ : R H₁ H₀ := rel_maxElem_left hR H₀ X
  have hH₁X : R H₁ X := rel_maxElem_right hR H₀ X
  have hL₀L₁ : R L₀ L₁ := rel_minElem_left hR L₀ X
  have hXL₁ : R X L₁ := rel_minElem_right hR L₀ X
  have hHH₁ : R H H₁ := rel_of_rel_maxElem hHH₀ hHX
  have hL₁L : R L₁ L := rel_minElem_of_rel hL₀L hXL
  have hH₁L₁ : StrictPart R H₁ L₁ :=
    hR.strictPart_of_rel_of_strictPart hH₁H₀ (hR.strictPart_of_strictPart_of_rel hH₀L₀ hL₀L₁)
  have hHL : StrictPart R H L :=
    hR.strictPart_of_rel_of_strictPart hHH₁ (hR.strictPart_of_strictPart_of_rel hH₁L₁ hL₁L)
  have hH₁L₀ : R H₁ L₀ := hR.trans hH₁H₀ hH₀L₀.1
  have hH₀L₁ : R H₀ L₁ := hR.trans hH₀L₀.1 hL₀L₁
  have hHL₁ : R H L₁ := hR.trans hHH₁ hH₁L₁.1
  have hH₁L : R H₁ L := hR.trans hH₁L₁.1 hL₁L
  have hsubX := intervalCoord_subinterval hR hIndep hCont hH₁L₁ hHH₁ hL₁L hH₁X hXL₁
  have hsubH₀ := intervalCoord_subinterval hR hIndep hCont hH₁L₁ hHH₁ hL₁L hH₁H₀ hH₀L₁
  have hsubL₀ := intervalCoord_subinterval hR hIndep hCont hH₁L₁ hHH₁ hL₁L hH₁L₀ hL₀L₁
  have hscale_pos : 0 < intervalCoord R H L H₁ - intervalCoord R H L L₁ := by
    rw [sub_pos, ← strictPart_iff_intervalCoord_lt hR hIndep hCont hHL hHH₁ hH₁L hHL₁ hL₁L]
    exact hH₁L₁
  have hscale_ne : intervalCoord R H L H₁ - intervalCoord R H L L₁ ≠ 0 := hscale_pos.ne'
  dsimp [calibratedUtility, H₁, L₁]
  have hnum : intervalCoord R H L X - intervalCoord R H L L₀ =
      (intervalCoord R H L H₁ - intervalCoord R H L L₁) *
        (intervalCoord R H₁ L₁ X - intervalCoord R H₁ L₁ L₀) := by linarith
  have hden : intervalCoord R H L H₀ - intervalCoord R H L L₀ =
      (intervalCoord R H L H₁ - intervalCoord R H L L₁) *
        (intervalCoord R H₁ L₁ H₀ - intervalCoord R H₁ L₁ L₀) := by linarith
  rw [hnum, hden, mul_div_mul_left _ _ hscale_ne]

/-- Forward direction of the vNM Utility Theorem: every preference relation on a real convex
space satisfying the vNM axioms admits an affine utility representation. -/
theorem exists_utility_of_isVNMPreference {R : M → M → Prop} (hV : IsVNMPreference R) :
    ∃ u : M → ℝ, RepresentsPreference R u ∧ IsAffineMap ℝ u := by
  rcases hV with ⟨hR, hIndep, hCont⟩
  by_cases htriv : ∀ A B : M, R A B
  · refine ⟨fun _ ↦ 0, fun A B ↦ ⟨fun _ ↦ le_rfl, fun _ ↦ htriv A B⟩, IsAffineMap.const 0⟩
  · push Not at htriv
    obtain ⟨L₀, H₀, hnot⟩ := htriv
    have hH₀L₀ : StrictPart R H₀ L₀ := hR.strictPart_iff_not.mpr hnot
    let u : M → ℝ := calibratedUtility R H₀ L₀
    refine ⟨u, ?_, isAffineMap_iff_map_convexCombPair.mpr ?_⟩
    · intro A B
      let H := maxElem R (maxElem R H₀ A) B
      let L := minElem R (minElem R L₀ A) B
      have hHH₀ : R H H₀ := hR.trans (rel_maxElem_left hR _ B) (rel_maxElem_left hR H₀ A)
      have hHA : R H A := hR.trans (rel_maxElem_left hR _ B) (rel_maxElem_right hR H₀ A)
      have hHB : R H B := rel_maxElem_right hR _ B
      have hL₀L : R L₀ L := hR.trans (rel_minElem_left hR L₀ A) (rel_minElem_left hR _ B)
      have hAL : R A L := hR.trans (rel_minElem_right hR L₀ A) (rel_minElem_left hR _ B)
      have hBL : R B L := rel_minElem_right hR _ B
      have hHL : StrictPart R H L :=
        hR.strictPart_of_rel_of_strictPart hHH₀ (hR.strictPart_of_strictPart_of_rel hH₀L₀ hL₀L)
      have hHL₀ : R H L₀ := hR.trans hHH₀ hH₀L₀.1
      have hH₀L : R H₀ L := hR.trans hH₀L₀.1 hL₀L
      have huA := calibratedUtility_eq_on_interval hR hIndep hCont hH₀L₀ hHH₀ hL₀L hHA hAL
      have huB := calibratedUtility_eq_on_interval hR hIndep hCont hH₀L₀ hHH₀ hL₀L hHB hBL
      have hden_pos : 0 < intervalCoord R H L H₀ - intervalCoord R H L L₀ := by
        rw [sub_pos, ← strictPart_iff_intervalCoord_lt hR hIndep hCont hHL hHH₀ hH₀L hHL₀ hL₀L]
        exact hH₀L₀
      change R A B ↔ u B ≤ u A
      dsimp [u]
      rw [huA, huB, div_le_div_iff_of_pos_right hden_pos, sub_le_sub_iff_right]
      exact rel_iff_intervalCoord_le hR hIndep hCont hHL hHA hAL hHB hBL
    · intro r hr0 hr1 A B
      let H := maxElem R (maxElem R H₀ A) B
      let L := minElem R (minElem R L₀ A) B
      have hHH₀ : R H H₀ := hR.trans (rel_maxElem_left hR _ B) (rel_maxElem_left hR H₀ A)
      have hHA : R H A := hR.trans (rel_maxElem_left hR _ B) (rel_maxElem_right hR H₀ A)
      have hHB : R H B := rel_maxElem_right hR _ B
      have hL₀L : R L₀ L := hR.trans (rel_minElem_left hR L₀ A) (rel_minElem_left hR _ B)
      have hAL : R A L := hR.trans (rel_minElem_right hR L₀ A) (rel_minElem_left hR _ B)
      have hBL : R B L := rel_minElem_right hR _ B
      have hHL : StrictPart R H L :=
        hR.strictPart_of_rel_of_strictPart hHH₀ (hR.strictPart_of_strictPart_of_rel hH₀L₀ hL₀L)
      have hHmix := rel_top_pairMix hR hIndep hHA hHB hr0 hr1
      have hmixL := rel_pairMix_bot hR hIndep hAL hBL hr0 hr1
      have huA := calibratedUtility_eq_on_interval hR hIndep hCont hH₀L₀ hHH₀ hL₀L hHA hAL
      have huB := calibratedUtility_eq_on_interval hR hIndep hCont hH₀L₀ hHH₀ hL₀L hHB hBL
      have huMix := calibratedUtility_eq_on_interval hR hIndep hCont hH₀L₀ hHH₀ hL₀L hHmix hmixL
      have hmixCoord := intervalCoord_pairMix hR hIndep hCont hHL hHA hAL hHB hBL hr0 hr1
      change u (pairMix r hr0 hr1 A B) = r * u A + (1 - r) * u B
      dsimp [u]
      rw [huMix, huA, huB, hmixCoord]
      ring

/-- **von Neumann–Morgenstern Utility Theorem**: a binary preference relation `R` on a real convex
space `M` satisfies completeness, transitivity, independence, and continuity if and only if it is
represented by an affine utility function `u : M → ℝ`. -/
theorem vnm_utility_theorem {R : M → M → Prop} :
    IsVNMPreference R ↔ ∃ u : M → ℝ, RepresentsPreference R u ∧ IsAffineMap ℝ u :=
  ⟨exists_utility_of_isVNMPreference,
    fun ⟨_, hrep, hu⟩ ↦ isVNMPreference_of_representsPreference_of_isAffineMap hrep hu⟩

/-- **von Neumann–Morgenstern Expected Utility Theorem** on finite-support lotteries
`Convexity.StdSimplex ℝ X`: `R` satisfies the vNM axioms if and only if there exists a base-outcome
utility `f : X → ℝ` whose expected value `A ↦ A.iConvexComb f` represents `R`. -/
theorem vnm_utility_theorem_expect {R : StdSimplex ℝ X → StdSimplex ℝ X → Prop} :
    IsVNMPreference R ↔
      ∃ f : X → ℝ, RepresentsPreference R (fun A : StdSimplex ℝ X ↦ A.iConvexComb f) := by
  rw [vnm_utility_theorem]
  constructor
  · rintro ⟨u, hrep, hu⟩
    refine ⟨fun x ↦ u (StdSimplex.single x), fun A B ↦ ?_⟩
    have hfun := isAffineMap_stdSimplex_iff_eq_iConvexComb.mp hu
    dsimp only
    rw [← hfun A, ← hfun B]
    exact hrep A B
  · rintro ⟨f, hrep⟩
    exact ⟨fun A ↦ A.iConvexComb f, hrep, (StdSimplex.affineMapMk (R := ℝ) f).isAffineMap⟩

/-- **Positive-Affine Uniqueness**: any two affine utility representations of the same preference
relation on a real convex space differ by a positive affine transformation `u₁ = a + b * u₂`
(`b > 0`). -/
theorem vnm_utility_unique_pos_affine {R : M → M → Prop} {u₁ u₂ : M → ℝ}
    (hrep₁ : RepresentsPreference R u₁) (hrep₂ : RepresentsPreference R u₂)
    (hu₁ : IsAffineMap ℝ u₁) (hu₂ : IsAffineMap ℝ u₂) :
    ∃ (a b : ℝ), 0 < b ∧ ∀ A : M, u₁ A = a + b * u₂ A := by
  rw [← strategicallyEquivalent_iff_exists_pos_affine hu₁ hu₂, strategicallyEquivalent_iff]
  intro A B
  rw [← hrep₁ B A, ← hrep₂ B A]

end VNMTheorem

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: on `Convexity.StdSimplex ℝ (Fin 2)`, the expected-value preference induced
by `fun i : Fin 2 ↦ (i : ℝ)` satisfies `IsVNMPreference` and strictly orders `single 1` above
`single 0`. -/
theorem exists_nontrivial_isVNMPreference :
    ∃ (R : StdSimplex ℝ (Fin 2) → StdSimplex ℝ (Fin 2) → Prop),
      IsVNMPreference R ∧ StrictPart R (StdSimplex.single 1) (StdSimplex.single 0) := by
  let f : Fin 2 → ℝ := fun i ↦ (i : ℝ)
  let R : StdSimplex ℝ (Fin 2) → StdSimplex ℝ (Fin 2) → Prop :=
    fun A B ↦ B.iConvexComb f ≤ A.iConvexComb f
  refine ⟨R, vnm_utility_theorem_expect.mpr ⟨f, fun _ _ ↦ Iff.rfl⟩, ?_⟩
  rw [strictPart_iff]
  simp [R, f]

/-- Sharpness witness: on `Convexity.StdSimplex ℝ (Fin 2)`, a preference relation represented by a
strictly convex utility `u(A) = (A.weights 1)^2 - A.weights 1` satisfies completeness and
transitivity (`Order.IsPreferenceRel`) but violates independence (`IsIndependentPref`). -/
theorem exists_isPreferenceRel_not_isIndependentPref :
    ∃ (R : StdSimplex ℝ (Fin 2) → StdSimplex ℝ (Fin 2) → Prop),
      IsPreferenceRel R ∧ ¬ IsIndependentPref R := by
  let u : StdSimplex ℝ (Fin 2) → ℝ := fun A ↦ (A.weights 1) ^ 2 - A.weights 1
  let R : StdSimplex ℝ (Fin 2) → StdSimplex ℝ (Fin 2) → Prop := fun A B ↦ u B ≤ u A
  refine ⟨R, (representsPreference_iff.mpr fun _ _ ↦ Iff.rfl).isPreferenceRel, ?_⟩
  intro hIndep
  let A : StdSimplex ℝ (Fin 2) := StdSimplex.single 0
  let B : StdSimplex ℝ (Fin 2) := StdSimplex.single 1
  have hAB : R A B := by
    change (B.weights 1) ^ 2 - B.weights 1 ≤ (A.weights 1) ^ 2 - A.weights 1
    simp [A, B]
  have hmix := (hIndep A B B (1 / 2) (by norm_num) (by norm_num)).mp hAB
  change u (pairMix (1 / 2) (by norm_num) (by norm_num) B B) ≤
    u (pairMix (1 / 2) (by norm_num) (by norm_num) A B) at hmix
  have h1 : (pairMix (1 / 2) (by norm_num) (by norm_num) A B).weights 1 = 1 / 2 := by
    rw [stdSimplex_weights_pairMix]
    simp only [A, B, StdSimplex.weights_single, Finsupp.single_apply]
    norm_num
  have h2 : (pairMix (1 / 2) (by norm_num) (by norm_num) B B).weights 1 = 1 := by
    rw [pairMix_same]
    simp [B]
  dsimp [u] at hmix
  rw [h1, h2] at hmix
  norm_num at hmix

end Witnesses

end GameTheory

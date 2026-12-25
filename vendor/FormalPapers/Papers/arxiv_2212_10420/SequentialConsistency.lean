module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Bowling, John D. Martin, David Abel,
Will Dabney, "Settling the Reward Hypothesis", arXiv:2212.10420 (v2),
https://arxiv.org/abs/2212.10420. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2212_10420.Counterexamples
public import Papers.arxiv_2212_10420.Foundations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sequential Consistency (Axiom 8)

Formalization of Section 12 (*Additional Comments on Multiple Objectives*, Axiom 8,
, lines 1084–1101) of Bowling, Martin, Abel, and Dabney,
*Settling the Reward Hypothesis* (`arXiv:2212.10420v2`,
`icml_paper.tex`).

## Main declarations

- `prefixMass`, `prefixMass_eq_sum_support`, `prefixMass_dirac`, `prefixMass_mix`,
  `prefixMass_nonneg`, `prefixMass_le_one`: probability mass assigned by a history distribution
  to histories sharing a given prefix `h`.
- `replacePrefix`, `replacePrefix_dirac_of_isPrefix`, `replacePrefix_dirac_of_not_isPrefix`,
  `replacePrefix_mix`, `replacePrefix_weights`, `expect_replacePrefix`,
  `replacePrefix_eq_self_of_prefixMass_eq_zero`,
  `replacePrefix_eq_prependHist_of_prefixMass_eq_one`, `complementPrefixDist`,
  `complementPrefixDist_weights`, `replacePrefix_eq_mix_of_prefixMass_lt_one`: prefix-replacement
  operation $C[h \to A]$ and its convex mixture decomposition.
- `IsSequentiallyConsistentPrefLiteral`, `IsSequentiallyConsistentPref`,
  `not_isSequentiallyConsistentPrefLiteral_of_strictPref`,
  `isSequentiallyConsistentPref_of_isIndependentPref`,
  `not_isSequentiallyConsistentPref_cmdpPref`, `nonvacuity_sequential_consistency_witness`:
  unguarded and positive-prefix-mass formulations of Axiom 8, refutation of the unguarded
  formulation when `prefixMass C h = 0`, derivation from Independence (Axiom 3), refutation
  for Constrained MDPs (Figure 2), and a concrete non-vacuity witness.

## Source correspondence

Corresponds to `icml_paper.tex` (`arXiv:2212.10420v2`), Section 12
(, lines 1084–1101).

## Formalization Notes

- **Section 12, Axiom 8 unguarded zero-prefix-mass case (lines 1087–1094)**: When $C$ assigns zero
  probability mass to histories having prefix $h$, $C[h \to A] = C = C[h \to B]$, refuting the
  literal equivalence whenever $h \cdot A \succ h \cdot B$
  (`not_isSequentiallyConsistentPrefLiteral_of_strictPref`). Guarding Axiom 8 by
  $0 < \mathrm{prefixMass}(C, h)$ (`IsSequentiallyConsistentPref`) makes it follow from
  Independence (`isSequentiallyConsistentPref_of_isIndependentPref`) while still being violated by
  Constrained MDPs (`not_isSequentiallyConsistentPref_cmdpPref`).
-/

public section

namespace Papers.arxiv_2212_10420

open Convexity Order GameTheory

/-! ### Section 12: Prefix Replacement and Sequential Consistency (Axiom 8) -/

section SequentialConsistency

variable {T : Type*} [DecidableEq T]

/-- The total probability mass assigned by `C : FinDist (List T)` to histories with prefix `h`. -/
noncomputable def prefixMass (C : FinDist (List T)) (h : List T) : ℝ :=
  FinDist.expect (fun x ↦ if h <+: x then 1 else 0) C

/-- Definitional unfolding of `prefixMass`. -/
theorem prefixMass_def (C : FinDist (List T)) (h : List T) :
    prefixMass C h = FinDist.expect (fun x ↦ if h <+: x then 1 else 0) C := by
  unfold prefixMass; rfl

/-- Explicit finite-support sum formula for `prefixMass C h`. -/
theorem prefixMass_eq_sum_support (C : FinDist (List T)) (h : List T) :
    prefixMass C h = ∑ x ∈ C.weights.support, if h <+: x then C.weights x else 0 := by
  rw [prefixMass_def, FinDist.expect_eq_sum_support]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> ring

/-- On a Dirac distribution `FinDist.dirac x`, `prefixMass` is `1` if `h <+: x` and `0` otherwise.
-/
@[simp]
theorem prefixMass_dirac (x h : List T) :
    prefixMass (FinDist.dirac x) h = if h <+: x then 1 else 0 := by
  rw [prefixMass_def, FinDist.expect_dirac]

/-- `prefixMass` is affine with respect to convex mixtures. -/
@[simp]
theorem prefixMass_mix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : FinDist (List T)) (h : List T) :
    prefixMass (FinDist.mix p hp0 hp1 A B) h = p * prefixMass A h + (1 - p) * prefixMass B h := by
  rw [prefixMass_def, FinDist.expect_mix, prefixMass_def, prefixMass_def]

/-- `prefixMass C h` is always nonnegative. -/
theorem prefixMass_nonneg (C : FinDist (List T)) (h : List T) : 0 ≤ prefixMass C h := by
  rw [prefixMass_def, ← FinDist.expect_const (0 : ℝ) C]
  refine FinDist.expect_mono fun x ↦ ?_
  split_ifs <;> norm_num

/-- `prefixMass C h` is always at most `1`. -/
theorem prefixMass_le_one (C : FinDist (List T)) (h : List T) : prefixMass C h ≤ 1 := by
  rw [prefixMass_def, ← FinDist.expect_const (1 : ℝ) C]
  refine FinDist.expect_mono fun x ↦ ?_
  split_ifs <;> norm_num

private lemma prefixMass_add_sum_compl (C : FinDist (List T)) (h : List T) :
    prefixMass C h + (∑ z ∈ C.weights.support, if h <+: z then 0 else C.weights z) = 1 := by
  rw [prefixMass_eq_sum_support, ← C.total, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs <;> ring

/-- Prefix-replacement distribution $C[h \to A]$ from Section 12 (line 1087): every history in the
support of `C` having prefix `h` is replaced by a sample from `prependHist h A` ($h \cdot A$),
while all other histories in `C` retain their probability mass. -/
noncomputable def replacePrefix (C : FinDist (List T)) (h : List T)
    (A : FinDist (List T)) : FinDist (List T) :=
  FinDist.bind C (fun x ↦ if h <+: x then prependHist h A else FinDist.dirac x)

/-- Definitional unfolding of `replacePrefix`. -/
theorem replacePrefix_def (C : FinDist (List T)) (h : List T) (A : FinDist (List T)) :
    replacePrefix C h A =
      FinDist.bind C (fun x ↦ if h <+: x then prependHist h A else FinDist.dirac x) := by
  unfold replacePrefix; rfl

/-- On a Dirac distribution `FinDist.dirac x` with `h <+: x`, `replacePrefix` yields `prependHist
h A`. -/
@[simp]
theorem replacePrefix_dirac_of_isPrefix {x h : List T} (hpre : h <+: x)
    (A : FinDist (List T)) :
    replacePrefix (FinDist.dirac x) h A = prependHist h A := by
  rw [replacePrefix_def, FinDist.bind_dirac]
  simp [hpre]

/-- On a Dirac distribution `FinDist.dirac x` with `¬ h <+: x`, `replacePrefix` leaves
`FinDist.dirac x` unchanged. -/
@[simp]
theorem replacePrefix_dirac_of_not_isPrefix {x h : List T} (hpre : ¬ h <+: x)
    (A : FinDist (List T)) :
    replacePrefix (FinDist.dirac x) h A = FinDist.dirac x := by
  rw [replacePrefix_def, FinDist.bind_dirac]
  simp [hpre]

/-- `replacePrefix` commutes with convex mixtures in its first argument. -/
@[simp]
theorem replacePrefix_mix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (C₁ C₂ : FinDist (List T)) (h : List T) (A : FinDist (List T)) :
    replacePrefix (FinDist.mix p hp0 hp1 C₁ C₂) h A =
      FinDist.mix p hp0 hp1 (replacePrefix C₁ h A) (replacePrefix C₂ h A) := by
  rw [replacePrefix_def, FinDist.bind_mix, replacePrefix_def, replacePrefix_def]

/-- Pointwise weight evaluation of `replacePrefix C h A` at any history `y`. -/
theorem replacePrefix_weights (C : FinDist (List T)) (h : List T)
    (A : FinDist (List T)) (y : List T) :
    (replacePrefix C h A).weights y =
      prefixMass C h * (prependHist h A).weights y +
        ∑ x ∈ C.weights.support,
          if h <+: x then 0 else C.weights x * (FinDist.dirac x).weights y := by
  rw [replacePrefix_def, FinDist.bind_weights, prefixMass_eq_sum_support, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> ring

/-- Expectation of any function `u : List T → ℝ` under `replacePrefix C h A`. -/
theorem expect_replacePrefix (u : List T → ℝ) (C : FinDist (List T)) (h : List T)
    (A : FinDist (List T)) :
    FinDist.expect u (replacePrefix C h A) =
      prefixMass C h * FinDist.expect u (prependHist h A) +
        ∑ x ∈ C.weights.support, if h <+: x then 0 else C.weights x * u x := by
  rw [replacePrefix_def, FinDist.expect_bind, FinDist.expect_eq_sum_support,
    prefixMass_eq_sum_support, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs
  · ring
  · rw [FinDist.expect_dirac]
    ring

/-- When `prefixMass C h = 0`, no history in `C.weights.support` has prefix `h`, so
`replacePrefix C h A = C`. -/
theorem replacePrefix_eq_self_of_prefixMass_eq_zero {C : FinDist (List T)} {h : List T}
    (hz : prefixMass C h = 0) (A : FinDist (List T)) :
    replacePrefix C h A = C := by
  have hzero_iff := (Finset.sum_eq_zero_iff_of_nonneg (s := C.weights.support)
    (f := fun z ↦ if h <+: z then C.weights z else 0) (fun z _ ↦ by
      split_ifs <;> simp [C.weights_nonneg z])).mp (by rw [← prefixMass_eq_sum_support, hz])
  have hno : ∀ x ∈ C.weights.support, ¬ h <+: x := fun x hx hpre ↦ by
    have hx0 := hzero_iff x hx
    simp only [hpre, ↓reduceIte] at hx0
    exact (Finsupp.mem_support_iff.mp hx) hx0
  ext y
  rw [replacePrefix_weights, hz, zero_mul, zero_add]
  have hsum :
      (∑ x ∈ C.weights.support, if h <+: x then 0 else C.weights x * (FinDist.dirac x).weights y) =
        ∑ x ∈ C.weights.support, C.weights x * (FinDist.dirac x).weights y :=
    Finset.sum_congr rfl fun x hx ↦ by simp [hno x hx]
  rw [hsum]
  by_cases hy : y ∈ C.weights.support
  · rw [Finset.sum_eq_single y]
    · rw [FinDist.dirac_weights_self, mul_one]
    · intro x _ hxy
      rw [FinDist.dirac_weights_of_ne hxy, mul_zero]
    · intro hno'
      exact absurd hy hno'
  · have hCy : C.weights y = 0 := by simpa [Finsupp.mem_support_iff] using hy
    rw [hCy]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxy : x ≠ y := fun heq ↦ hy (heq ▸ hx)
    rw [FinDist.dirac_weights_of_ne hxy, mul_zero]

/-- When `prefixMass C h = 1`, every history in `C.weights.support` has prefix `h`, so
`replacePrefix C h A = prependHist h A`. -/
theorem replacePrefix_eq_prependHist_of_prefixMass_eq_one {C : FinDist (List T)} {h : List T}
    (hone : prefixMass C h = 1) (A : FinDist (List T)) :
    replacePrefix C h A = prependHist h A := by
  have hcomp_zero : (∑ z ∈ C.weights.support, if h <+: z then 0 else C.weights z) = 0 := by
    linarith [prefixMass_add_sum_compl C h]
  have hzero_iff := (Finset.sum_eq_zero_iff_of_nonneg (s := C.weights.support)
    (f := fun z ↦ if h <+: z then 0 else C.weights z) (fun z _ ↦ by
      split_ifs <;> simp [C.weights_nonneg z])).mp hcomp_zero
  have hall : ∀ x ∈ C.weights.support, h <+: x := fun x hx ↦ by
    by_contra hnot
    have hx0 := hzero_iff x hx
    simp only [hnot, ↓reduceIte] at hx0
    exact (Finsupp.mem_support_iff.mp hx) hx0
  ext y
  rw [replacePrefix_weights, hone, one_mul]
  have hzero :
      (∑ x ∈ C.weights.support, if h <+: x then 0 else C.weights x * (FinDist.dirac x).weights y) =
        0 :=
    Finset.sum_eq_zero fun x hx ↦ by simp [hall x hx]
  rw [hzero, add_zero]

/-- The normalized complementary distribution supported on histories in `C` not starting with
the prefix `h`, well-defined whenever `prefixMass C h < 1`. -/
noncomputable def complementPrefixDist (C : FinDist (List T)) (h : List T)
    (hlt : prefixMass C h < 1) : FinDist (List T) where
  weights :=
    C.weights.sum (fun x w ↦
      if h <+: x then 0
      else ((1 - prefixMass C h)⁻¹ * w) • (FinDist.dirac x).weights)
  nonneg y := by
    rw [Finsupp.sum_apply]
    refine Finsupp.sum_nonneg fun x _ ↦ ?_
    split_ifs
    · exact le_rfl
    · simp only [Finsupp.smul_apply, smul_eq_mul]
      have hden : 0 ≤ (1 - prefixMass C h)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hlt.le)
      exact mul_nonneg (mul_nonneg hden (C.weights_nonneg x)) ((FinDist.dirac x).weights_nonneg y)
  total := by
    rw [Finsupp.sum_sum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    have hterm :
        ∀ x,
          ((if h <+: x then (0 : List T →₀ ℝ)
            else ((1 - prefixMass C h)⁻¹ * C.weights x) • (FinDist.dirac x).weights).sum
              fun _ u ↦ u) =
            if h <+: x then 0 else (1 - prefixMass C h)⁻¹ * C.weights x := by
      intro x
      split_ifs
      · exact Finsupp.sum_zero_index
      · rw [Finsupp.sum_smul_index (fun _ ↦ rfl), ← Finsupp.mul_sum,
          (FinDist.dirac x).total, mul_one]
    have hcongr :
        (C.weights.sum fun x w ↦
          (if h <+: x then (0 : List T →₀ ℝ)
            else ((1 - prefixMass C h)⁻¹ * w) • (FinDist.dirac x).weights).sum
              fun _ u ↦ u) =
        ∑ x ∈ C.weights.support, if h <+: x then 0 else (1 - prefixMass C h)⁻¹ * C.weights x :=
      Finset.sum_congr rfl fun x _ ↦ hterm x
    rw [hcongr]
    have hpull :
        (∑ x ∈ C.weights.support, if h <+: x then 0 else (1 - prefixMass C h)⁻¹ * C.weights x) =
          (1 - prefixMass C h)⁻¹ * ∑ x ∈ C.weights.support, if h <+: x then 0 else C.weights x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> ring
    have hcomp :
        (∑ x ∈ C.weights.support, if h <+: x then 0 else C.weights x) = 1 - prefixMass C h := by
      linarith [prefixMass_add_sum_compl C h]
    rw [hpull, hcomp, inv_mul_cancel₀ (sub_ne_zero.mpr hlt.ne')]

/-- Definitional unfolding of the weight function of `complementPrefixDist C h hlt`. -/
theorem complementPrefixDist_def (C : FinDist (List T)) (h : List T)
    (hlt : prefixMass C h < 1) :
    (complementPrefixDist C h hlt).weights =
      C.weights.sum (fun x w ↦
        if h <+: x then 0
        else ((1 - prefixMass C h)⁻¹ * w) • (FinDist.dirac x).weights) := by
  unfold complementPrefixDist; rfl

/-- Pointwise weight evaluation of `complementPrefixDist C h hlt`. -/
theorem complementPrefixDist_weights (C : FinDist (List T)) (h : List T)
    (hlt : prefixMass C h < 1) (y : List T) :
    (complementPrefixDist C h hlt).weights y =
      ∑ x ∈ C.weights.support,
        if h <+: x then 0
        else (1 - prefixMass C h)⁻¹ * C.weights x * (FinDist.dirac x).weights y := by
  rw [complementPrefixDist_def, Finsupp.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  split_ifs
  · simp
  · simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc]

/-- Mixture decomposition of `replacePrefix`: whenever `prefixMass C h < 1`, `replacePrefix C h A`
is the convex mixture of `prependHist h A` and `complementPrefixDist C h hlt` with weight
`prefixMass C h`. -/
theorem replacePrefix_eq_mix_of_prefixMass_lt_one {C : FinDist (List T)} {h : List T}
    (hlt : prefixMass C h < 1) (A : FinDist (List T)) :
    replacePrefix C h A =
      FinDist.mix (prefixMass C h) (prefixMass_nonneg C h) hlt.le
        (prependHist h A) (complementPrefixDist C h hlt) := by
  ext y
  rw [replacePrefix_weights, FinDist.mix_weights, complementPrefixDist_weights, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hne : 1 - prefixMass C h ≠ 0 := sub_ne_zero.mpr hlt.ne'
  split_ifs
  · ring
  · calc
      C.weights x * (FinDist.dirac x).weights y =
          ((1 - prefixMass C h) * (1 - prefixMass C h)⁻¹) *
            (C.weights x * (FinDist.dirac x).weights y) := by
        rw [mul_inv_cancel₀ hne, one_mul]
      _ = (1 - prefixMass C h) *
          ((1 - prefixMass C h)⁻¹ * C.weights x * (FinDist.dirac x).weights y) := by ring

/-- Literal unguarded formulation of Axiom 8 (, Section 12, line
1093) quantifying over all `A, B, C : FinDist (List T)` and `h : List T` without requiring `0 <
prefixMass C h`. -/
def IsSequentiallyConsistentPrefLiteral
    (pref : FinDist (List T) → FinDist (List T) → Prop) : Prop :=
  ∀ (A B C : FinDist (List T)) (h : List T),
    StrictPref pref (prependHist h A) (prependHist h B) ↔
      StrictPref pref (replacePrefix C h A) (replacePrefix C h B)

/-- Definitional unfolding of `IsSequentiallyConsistentPrefLiteral`. -/
theorem isSequentiallyConsistentPrefLiteral_def
    (pref : FinDist (List T) → FinDist (List T) → Prop) :
    IsSequentiallyConsistentPrefLiteral pref =
      (∀ (A B C : FinDist (List T)) (h : List T),
        StrictPref pref (prependHist h A) (prependHist h B) ↔
          StrictPref pref (replacePrefix C h A) (replacePrefix C h B)) := by
  unfold IsSequentiallyConsistentPrefLiteral; rfl

/-- Characterization of `IsSequentiallyConsistentPrefLiteral`. -/
@[simp]
theorem isSequentiallyConsistentPrefLiteral_iff
    (pref : FinDist (List T) → FinDist (List T) → Prop) :
    IsSequentiallyConsistentPrefLiteral pref ↔
      ∀ (A B C : FinDist (List T)) (h : List T),
        StrictPref pref (prependHist h A) (prependHist h B) ↔
          StrictPref pref (replacePrefix C h A) (replacePrefix C h B) := by
  rw [isSequentiallyConsistentPrefLiteral_def]

/-- Guarded formulation of Axiom 8 (Sequential Consistency, ,
Section 12, lines 1087–1094 and Footnote 5): for all `A, B, C : FinDist (List T)` and `h : List T`
such that `0 < prefixMass C h`, $h \cdot A \succ h \cdot B$ iff $C[h \to A] \succ C[h \to B]$. -/
def IsSequentiallyConsistentPref
    (pref : FinDist (List T) → FinDist (List T) → Prop) : Prop :=
  ∀ (A B C : FinDist (List T)) (h : List T),
    0 < prefixMass C h →
      (StrictPref pref (prependHist h A) (prependHist h B) ↔
        StrictPref pref (replacePrefix C h A) (replacePrefix C h B))

/-- Definitional unfolding of `IsSequentiallyConsistentPref`. -/
theorem isSequentiallyConsistentPref_def
    (pref : FinDist (List T) → FinDist (List T) → Prop) :
    IsSequentiallyConsistentPref pref =
      (∀ (A B C : FinDist (List T)) (h : List T),
        0 < prefixMass C h →
          (StrictPref pref (prependHist h A) (prependHist h B) ↔
            StrictPref pref (replacePrefix C h A) (replacePrefix C h B))) := by
  unfold IsSequentiallyConsistentPref; rfl

/-- Characterization of `IsSequentiallyConsistentPref`. -/
@[simp]
theorem isSequentiallyConsistentPref_iff
    (pref : FinDist (List T) → FinDist (List T) → Prop) :
    IsSequentiallyConsistentPref pref ↔
      ∀ (A B C : FinDist (List T)) (h : List T),
        0 < prefixMass C h →
          (StrictPref pref (prependHist h A) (prependHist h B) ↔
            StrictPref pref (replacePrefix C h A) (replacePrefix C h B)) := by
  rw [isSequentiallyConsistentPref_def]

/-- Counterexample to the unguarded literal statement of Axiom 8 when `prefixMass C h = 0`:
whenever there exist `A, B`, a prefix `h`, and a history `x` not having `h` as a prefix such that
$h \cdot A \succ h \cdot B$, taking $C = \mathrm{dirac}\,x$ gives $C[h \to A] = C = C[h \to B]$,
refuting `IsSequentiallyConsistentPrefLiteral pref`. -/
theorem not_isSequentiallyConsistentPrefLiteral_of_strictPref
    {pref : FinDist (List T) → FinDist (List T) → Prop}
    {A B : FinDist (List T)} {h x : List T}
    (hpre : ¬ h <+: x) (hstrict : StrictPref pref (prependHist h A) (prependHist h B)) :
    ¬ IsSequentiallyConsistentPrefLiteral pref := by
  rw [isSequentiallyConsistentPrefLiteral_iff]
  intro hlit
  have hiff := (hlit A B (FinDist.dirac x) h).mp hstrict
  rw [replacePrefix_dirac_of_not_isPrefix hpre A,
    replacePrefix_dirac_of_not_isPrefix hpre B, strictPref_iff] at hiff
  exact hiff.2 hiff.1

/-- Independence (Axiom 3) implies Sequential Consistency (Axiom 8) under the positive-prefix-mass
condition `0 < prefixMass C h` (Section 12, line 1100). -/
theorem isSequentiallyConsistentPref_of_isIndependentPref
    {pref : FinDist (List T) → FinDist (List T) → Prop}
    (hind : IsIndependentPref pref) :
    IsSequentiallyConsistentPref pref := by
  rw [isSequentiallyConsistentPref_iff]
  intro A B C h hpos
  rcases lt_or_eq_of_le (prefixMass_le_one C h) with hlt | heq
  · rw [replacePrefix_eq_mix_of_prefixMass_lt_one hlt A,
      replacePrefix_eq_mix_of_prefixMass_lt_one hlt B]
    dsimp only [IsIndependentPref] at hind
    rw [GameTheory.isIndependentPref_iff] at hind
    have h1 := hind (prependHist h A) (prependHist h B) (complementPrefixDist C h hlt)
      (prefixMass C h) hpos hlt
    have h2 := hind (prependHist h B) (prependHist h A) (complementPrefixDist C h hlt)
      (prefixMass C h) hpos hlt
    change
      (pref (prependHist h A) (prependHist h B) ∧ ¬ pref (prependHist h B) (prependHist h A)) ↔
        (pref
          (FinDist.mix (prefixMass C h) hpos.le hlt.le (prependHist h A)
            (complementPrefixDist C h hlt))
          (FinDist.mix (prefixMass C h) hpos.le hlt.le (prependHist h B)
            (complementPrefixDist C h hlt)) ∧
        ¬ pref
          (FinDist.mix (prefixMass C h) hpos.le hlt.le (prependHist h B)
            (complementPrefixDist C h hlt))
          (FinDist.mix (prefixMass C h) hpos.le hlt.le (prependHist h A)
            (complementPrefixDist C h hlt)))
    rw [h1, h2]
  · rw [replacePrefix_eq_prependHist_of_prefixMass_eq_one heq A,
      replacePrefix_eq_prependHist_of_prefixMass_eq_one heq B]

/-- Constrained MDP preferences from Figure 2 (`cmdpPref`) violate Sequential Consistency (Axiom
8) even when `0 < prefixMass C h` (Section 12, line 1100): taking $h = [L]$, $A =
\mathrm{dirac}\,[L]$, $B = \mathrm{dirac}\,[R]$, and $C = \frac{1}{2} \mathrm{dirac}\,LL +
\frac{1}{2} \mathrm{dirac}\,RR$ gives $\mathrm{prefixMass}(C, h) = 1/2 > 0$ and $C[h \to A] \succ
C[h \to B]$, while $h \cdot A = LL$ and $h \cdot B = LR$ are both infeasible and hence
indifferent. -/
theorem not_isSequentiallyConsistentPref_cmdpPref :
    ¬ IsSequentiallyConsistentPref cmdpPref := by
  rw [isSequentiallyConsistentPref_iff]
  intro hseq
  set h : List Bool := [false]
  set A : FinDist (List Bool) := FinDist.dirac [false]
  set B : FinDist (List Bool) := FinDist.dirac [true]
  set C : FinDist (List Bool) :=
    FinDist.mix (1 / 2) (by norm_num) (by norm_num)
      (FinDist.dirac cmdpHistLL) (FinDist.dirac cmdpHistRR)
  have hpre_LL : h <+: cmdpHistLL := by
    rw [cmdpHistLL_def]
    exact ⟨[false], rfl⟩
  have hpre_RR : ¬ h <+: cmdpHistRR := by
    rw [cmdpHistRR_def]
    decide
  have hmass : 0 < prefixMass C h := by
    simp only [C, prefixMass_mix, prefixMass_dirac, hpre_LL, hpre_RR, ↓reduceIte]
    norm_num
  have hrepA : replacePrefix C h A = C := by
    rw [replacePrefix_mix, replacePrefix_dirac_of_isPrefix hpre_LL,
      replacePrefix_dirac_of_not_isPrefix hpre_RR, prependHist_dirac]
    simp only [C, h, cmdpHistLL_def, List.singleton_append]
  have hrepB : replacePrefix C h B = cmdpDistBCont := by
    rw [replacePrefix_mix, replacePrefix_dirac_of_isPrefix hpre_LL,
      replacePrefix_dirac_of_not_isPrefix hpre_RR, prependHist_dirac, cmdpDistBCont_def,
      cmdpHistLR_def]
    rfl
  have hfeasC : cmdpFeasible C := by
    rw [cmdpFeasible_iff]
    simp only [C, cmdpHistLL_def, cmdpHistRR_def, FinDist.expect_mix, FinDist.expect_dirac,
      cmdpReward2_def]
    norm_num
  have hr1C : FinDist.expect cmdpReward1 C = 1 / 2 := by
    simp only [C, cmdpHistLL_def, cmdpHistRR_def, FinDist.expect_mix, FinDist.expect_dirac,
      cmdpReward1_def]
    norm_num
  have hstrict_rep : StrictPref cmdpPref (replacePrefix C h A) (replacePrefix C h B) := by
    rw [hrepA, hrepB, strictPref_iff, cmdpPref_iff, cmdpPref_iff]
    refine ⟨Or.inr (Or.inl ⟨hfeasC, cmdpFeasible_cmdpDistBCont, ?_⟩), ?_⟩
    · rw [hr1C, expect_cmdpDistBCont.1]
      norm_num
    · rintro (⟨_, hnC⟩ | ⟨_, _, hle⟩ | ⟨hnBc, _⟩)
      · exact hnC hfeasC
      · rw [hr1C, expect_cmdpDistBCont.1] at hle
        linarith
      · exact hnBc cmdpFeasible_cmdpDistBCont
  have hnot_strict_prep : ¬ StrictPref cmdpPref (prependHist h A) (prependHist h B) := by
    rw [strictPref_iff]
    intro hcontra
    apply hcontra.2
    have hinfeasA : ¬ cmdpFeasible (prependHist h A) := by
      simp only [h, A, prependHist_dirac, List.singleton_append, cmdpFeasible_iff,
        FinDist.expect_dirac, cmdpReward2_def]
      norm_num
    have hinfeasB : ¬ cmdpFeasible (prependHist h B) := by
      simp only [h, B, prependHist_dirac, List.singleton_append, cmdpFeasible_iff,
        FinDist.expect_dirac, cmdpReward2_def]
      norm_num
    rw [cmdpPref_iff]
    exact Or.inr (Or.inr ⟨hinfeasB, hinfeasA⟩)
  exact hnot_strict_prep ((hseq A B C h hmass).mpr hstrict_rep)

/-- Non-vacuity witness for Sequential Consistency: on `List Bool`, the expected-utility vNM
preference `expectPref (undiscountedReturn riskStepReward)` satisfies both
`IsSequentiallyConsistentPref` and `IsVNMPreference`, admits a non-trivial mixture
`C = 1/2 dirac [false, false] + 1/2 dirac [true, false]` with `0 < prefixMass C [false] < 1`
preserving strict preference under `replacePrefix`, and violates the unguarded
`IsSequentiallyConsistentPrefLiteral` formulation. -/
theorem nonvacuity_sequential_consistency_witness :
    ∃ (pref : FinDist (List Bool) → FinDist (List Bool) → Prop)
      (A B C : FinDist (List Bool)) (h : List Bool),
      IsVNMPreference pref ∧
      IsSequentiallyConsistentPref pref ∧
      0 < prefixMass C h ∧ prefixMass C h < 1 ∧
      StrictPref pref (prependHist h A) (prependHist h B) ∧
      StrictPref pref (replacePrefix C h A) (replacePrefix C h B) ∧
      ¬ IsSequentiallyConsistentPrefLiteral pref := by
  let pref := expectPref (undiscountedReturn riskStepReward)
  let A : FinDist (List Bool) := FinDist.dirac [true]
  let B : FinDist (List Bool) := FinDist.dirac [false]
  let C : FinDist (List Bool) :=
    FinDist.mix (1 / 2) (by norm_num) (by norm_num)
      (FinDist.dirac [false, false]) (FinDist.dirac [true, false])
  let h : List Bool := [false]
  have hVNM : IsVNMPreference pref := isVNMPreference_expectPref (undiscountedReturn riskStepReward)
  have hSeq : IsSequentiallyConsistentPref pref :=
    isSequentiallyConsistentPref_of_isIndependentPref hVNM.independent
  have hpre1 : h <+: [false, false] := ⟨[false], rfl⟩
  have hpre2 : ¬ h <+: [true, false] := by decide
  have hmass_eq : prefixMass C h = 1 / 2 := by
    simp only [C, prefixMass_mix, prefixMass_dirac, hpre1, hpre2, ↓reduceIte]
    norm_num
  have hpos : 0 < prefixMass C h := by linarith
  have hlt : prefixMass C h < 1 := by linarith
  have hstrict_prep : StrictPref pref (prependHist h A) (prependHist h B) := by
    rw [strictPref_expectPref_iff]
    simp only [h, A, B, prependHist_dirac, List.singleton_append, FinDist.expect_dirac,
      undiscountedReturn_cons, undiscountedReturn_nil, riskStepReward_false, riskStepReward_true]
    norm_num
  have hstrict_rep : StrictPref pref (replacePrefix C h A) (replacePrefix C h B) :=
    (hSeq A B C h hpos).mp hstrict_prep
  have hnot_lit : ¬ IsSequentiallyConsistentPrefLiteral pref :=
    not_isSequentiallyConsistentPrefLiteral_of_strictPref hpre2 hstrict_prep
  exact ⟨pref, A, B, C, h, hVNM, hSeq, hpos, hlt, hstrict_prep, hstrict_rep, hnot_lit⟩

end SequentialConsistency

end Papers.arxiv_2212_10420

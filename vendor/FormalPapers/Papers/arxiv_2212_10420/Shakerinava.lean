module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bowling, John D. Martin, David
   Abel, Will Dabney, "Settling the Reward Hypothesis", arXiv:2212.10420,
   https://arxiv.org/abs/2212.10420. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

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

public import Papers.arxiv_2212_10420.Foundations
public import Papers.arxiv_2212_10420.VNMUtility

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relationship to Shakerinava & Ravanbakhsh (2022): Memoryless and Additivity Axioms

Formalization of Section 6.1 (Axiom 6 , Theorem 6.1
, Axiom 7 , and Theorem 6.2
`\additivitytheorem`) and Appendix B / Section 9 (proofs of Theorems 6.1 and 6.2 and Lemma 9.2,
) of Bowling, Martin, Abel, and Dabney, *Settling the Reward Hypothesis*
(`arXiv:2212.10420v2`, `icml_paper.tex`).

## Main declarations

- `IsMemorylessPref`, `isMemorylessPref_def`,
  `isMemorylessPref_iff`: Axiom 6 (Memoryless axiom of Shakerinava &
  Ravanbakhsh, 2022).
- `temporalGammaIndifferent_iff_utility_eq`: characterization of Temporal
  `γ`-Indifference in terms of a representing mixture-affine vNM utility functional.
- `zeroDiscountReward`, `zeroDiscountGamma`,
  `zeroDiscountUtility`, `zeroDiscountPref`,
  `memoryless_counterexample_gamma_eq_zero`,
  `indiff_all_of_isMemorylessPref_of_gamma_eq_zero`: concrete counterexample
  on `Bool × Bool` showing that the `γ(t) = 0` boundary case of Theorem 6.1 satisfies Axioms 1–5
  with `γ(t) ∈ [0, 1] ⊆ ℝ_{≥ 0}` while violating the Memoryless axiom whenever preferences are
  non-trivial.
- `memoryless_iff_temporalGammaIndifferent_pos`: Theorem 6.1 repaired with
  strict positivity `γ(t) > 0` matching the proof in Appendix B (line 786).
- `IsAdditivePref`, `isAdditivePref_def`,
  `isAdditivePref_iff`, `IsSingleStepAdditivePref`,
  `isSingleStepAdditivePref_def`,
  `isSingleStepAdditivePref_iff`: Axiom 7 (Additivity axiom of Shakerinava &
  Ravanbakhsh, 2022) in general history-prefix form and single-transition form.
- `indiff_mix_prependTrans_swap`,
  `indiff_mix_prependHist_swap`: Lemma 9.2 for single
  transitions and general history prefixes.
- `additivity_iff_temporalGammaIndifferent_const_one`: Theorem 6.2
  characterizing Axioms 1–5 with `γ(t) = 1` by Axioms 1–4 and the Additivity axiom.
- `singleStepAdditive_of_const_discount_zero_reward`,
  `not_temporalGammaIndifferent_one_of_half_discount`: proof that the
  single-transition restriction of Additivity holds for any constant discount factor `c` (such as
  `c = 1 / 2`) without forcing `γ = 1`, explaining why Appendix B line 920 requires the empty
  history `ε = [] ∈ List T`.

## Source correspondence

Corresponds to `icml_paper.tex` (`arXiv:2212.10420v2`):
- Section 6.1 (, ,
  , `\additivitytheorem`, lines 494–521):
  `IsMemorylessPref`,
  `memoryless_iff_temporalGammaIndifferent_pos`,
  `IsAdditivePref`,
  `additivity_iff_temporalGammaIndifferent_const_one`.
- Section 9 / Appendix B (proofs of Theorems 6.1 and 6.2 and Lemma 9.2 ,
  lines 777–838 and 885–964):
  `temporalGammaIndifferent_iff_utility_eq`,
  `memoryless_counterexample_gamma_eq_zero`,
  `indiff_mix_prependTrans_swap`,
  `indiff_mix_prependHist_swap`,
  `IsSingleStepAdditivePref`,
  `singleStepAdditive_of_const_discount_zero_reward`,
  `not_temporalGammaIndifferent_one_of_half_discount`.

## Formalization Notes

1. **Theorem 6.1 (, line 504 vs. Appendix B line 786)**:
   The main text states Theorem 6.1 with $\gamma(t)$ relaxed to $\mathbb{R}_{\ge 0}$, which
   includes $\gamma(t) = 0$. However, when $\gamma(t) = 0$, Temporal $\gamma$-Indifference forces
   $t \cdot A \sim t \cdot B$ for all distributions $A, B \in \Delta(\mathcal{H})$, whereas the
   Memoryless axiom ($A \preceq B \iff t \cdot A \preceq t \cdot B$) then forces $A \sim B$ for all
   $A, B$. Indeed, the authors' proof of the $\implies$ direction in Appendix B (line 786)
   explicitly assumes $\gamma(t) > 0$ ("Take some $t$ from $\mathcal{O} \times \mathcal{A}$, and
   let $\gamma(t) > 0$"), and the $\impliedby$ direction (line 820) invokes Lemma 9.1, which
   yields a strictly positive scale factor $b = \gamma(t) > 0$.
   We formalize a concrete counterexample on `Bool × Bool` with $\gamma(t) = 0$
   (`memoryless_counterexample_gamma_eq_zero`) and prove the exact equivalence for
   $\gamma(t) > 0$ (`memoryless_iff_temporalGammaIndifferent_pos`).
2. **Appendix B proof of Theorem 6.2 (lines 891–920 vs. Axiom 7 line 512)**:
   In the main text (Axiom 7, line 512), Additivity quantifies over arbitrary finite histories
   $h_1, h_2 \in \mathcal{H}$. In Appendix B (lines 891 and 915), the proof writes single
   transitions $t, t' \in \mathcal{O} \times \mathcal{A}$ and then in line 920 substitutes the
   empty history $t' = \epsilon \in \mathcal{H}$ (which has length $0$ and is not a single
   transition in $\mathcal{O} \times \mathcal{A}$). We prove Theorem 6.2 for Axiom 7 as stated on
   histories (`additivity_iff_temporalGammaIndifferent_const_one`), and also show that restricting
   Additivity strictly to single transitions $t_1, t_2 \in T$ (`IsSingleStepAdditivePref`) is
   satisfied by any constant discount factor $\gamma(t) = c$ (e.g. $c = 1/2$) without implying
   Temporal $\gamma$-Indifference for $\gamma = 1$
   (`singleStepAdditive_of_const_discount_zero_reward` and
   `not_temporalGammaIndifferent_one_of_half_discount`).
-/

public section

namespace Papers.arxiv_2212_10420

open Convexity Order GameTheory

/-! ### Helper Lemmas on Prepending and Temporal γ-Indifference -/

section Helpers

variable {T : Type*}

/-- Prepending a singleton history `[t]` coincides with prepending the single transition `t`. -/
theorem prependHist_singleton (t : T) (A : FinDist (List T)) :
    prependHist [t] A = prependTrans t A := by
  rw [prependHist_cons, prependHist_nil]

/-- If `u : FinDist (List T) → ℝ` is mixture-affine, then for any transition `t : T`, the shifted
functional `A ↦ u (prependTrans t A)` is also mixture-affine. -/
theorem IsMixtureAffine.comp_prependTrans {u : FinDist (List T) → ℝ} (hu : IsMixtureAffine u)
    (t : T) : IsMixtureAffine (fun A ↦ u (prependTrans t A)) := by
  rw [isMixtureAffine_iff_binary] at hu ⊢
  intro p hp0 hp1 A B
  rw [prependTrans_mix, hu p hp0 hp1 (prependTrans t A) (prependTrans t B)]

/-- If `u : FinDist (List T) → ℝ` is mixture-affine, then for any history prefix `h : List T`, the
shifted functional `A ↦ u (prependHist h A)` is also mixture-affine. -/
theorem IsMixtureAffine.comp_prependHist {u : FinDist (List T) → ℝ} (hu : IsMixtureAffine u)
    (h : List T) : IsMixtureAffine (fun A ↦ u (prependHist h A)) := by
  rw [isMixtureAffine_iff_binary] at hu ⊢
  intro p hp0 hp1 A B
  rw [prependHist_mix, hu p hp0 hp1 (prependHist h A) (prependHist h B)]

/-- Under a representing mixture-affine utility functional `u`, Temporal `γ`-Indifference is
equivalent to the linear utility identity
`u (prependTrans t A) + γ t * u B = u (prependTrans t B) + γ t * u A` for all `A, B` and `t`. -/
theorem temporalGammaIndifferent_iff_utility_eq
    {pref : FinDist (List T) → FinDist (List T) → Prop} {u : FinDist (List T) → ℝ}
    (hrep : RepresentsPref pref u) (hu : IsMixtureAffine u)
    (γ : T → ℝ) (hγ : ∀ t, 0 ≤ γ t) :
    IsTemporalGammaIndifferent pref γ hγ ↔
      ∀ (A B : FinDist (List T)) (t : T),
        u (prependTrans t A) + γ t * u B = u (prependTrans t B) + γ t * u A := by
  have hu_mix := isMixtureAffine_iff_binary.mp hu
  rw [isTemporalGammaIndifferent_iff]
  refine ⟨fun h A B t ↦ ?_, fun h A B t ↦ ?_⟩
  · have hind := hrep.antisymmRel_iff.mp (h A B t)
    rw [hu_mix, hu_mix, one_sub_inv_add_one (γ t) (hγ t)] at hind
    have hpos : 0 < γ t + 1 := by linarith [hγ t]
    have hne : γ t + 1 ≠ 0 := hpos.ne'
    have hmul := congr_arg (fun x ↦ (γ t + 1) * x) hind
    have hL :
        (γ t + 1) * (1 / (γ t + 1) * u (prependTrans t A) + γ t / (γ t + 1) * u B) =
          u (prependTrans t A) + γ t * u B := by
      field_simp [hne]
    have hR :
        (γ t + 1) * (1 / (γ t + 1) * u (prependTrans t B) + γ t / (γ t + 1) * u A) =
          u (prependTrans t B) + γ t * u A := by
      field_simp [hne]
    linarith
  · rw [indiff_iff, Order.representsPreference_iff.mp hrep,
      Order.representsPreference_iff.mp hrep, and_comm, ← le_antisymm_iff,
      hu_mix, hu_mix, one_sub_inv_add_one (γ t) (hγ t)]
    have hpos : 0 < γ t + 1 := by linarith [hγ t]
    have hne : γ t + 1 ≠ 0 := hpos.ne'
    have hEq := h A B t
    field_simp [hne]
    linarith

/-- Expectation of `discountedReturn r γ` after prepending a transition `t` satisfies the affine
Bellman relation `expect (discountedReturn r γ) (prependTrans t A) = r t + γ t * expect ... A`. -/
theorem expect_discountedReturn_prependTrans (r γ : T → ℝ) (t : T) (A : FinDist (List T)) :
    FinDist.expect (discountedReturn r γ) (prependTrans t A) =
      r t + γ t * FinDist.expect (discountedReturn r γ) A := by
  rw [expect_prependTrans]
  simp only [discountedReturn_cons]
  rw [FinDist.expect_add, FinDist.expect_const, FinDist.expect_const_mul]

/-- Any preference relation represented by the expected discounted return of `(r, γ)` with
`∀ t, 0 ≤ γ t` satisfies both the vNM axioms and Temporal `γ`-Indifference. -/
theorem isTemporalGammaIndifferent_of_representsPref_discountedReturn
    {pref : FinDist (List T) → FinDist (List T) → Prop} (r γ : T → ℝ) (hγ : ∀ t, 0 ≤ γ t)
    (hrep : RepresentsPref pref (FinDist.expect (discountedReturn r γ))) :
    IsTemporalGammaIndifferent pref γ hγ := by
  rw [temporalGammaIndifferent_iff_utility_eq hrep
    (isMixtureAffine_expect (discountedReturn r γ)) γ hγ]
  intro A B t
  rw [expect_discountedReturn_prependTrans, expect_discountedReturn_prependTrans]
  ring

end Helpers

/-! ### Section 6.1 & Appendix B: Axiom 6 (Memoryless Axiom) and Theorem 6.1 -/

section Memoryless

variable {T : Type*}

/-- **Axiom 6** (Memoryless; Shakerinava & Ravanbakhsh, 2022, ):
Prepending any transition `t : T` preserves and reflects weak preference between history
distributions: `A ≿ B ↔ t · A ≿ t · B`. -/
def IsMemorylessPref (pref : FinDist (List T) → FinDist (List T) → Prop) : Prop :=
  ∀ (t : T) (A B : FinDist (List T)),
    pref A B ↔ pref (prependTrans t A) (prependTrans t B)

/-- Definitional unfolding of `IsMemorylessPref`. -/
theorem isMemorylessPref_def (pref : FinDist (List T) → FinDist (List T) → Prop) :
    IsMemorylessPref pref =
      (∀ (t : T) (A B : FinDist (List T)),
        pref A B ↔ pref (prependTrans t A) (prependTrans t B)) := by
  unfold IsMemorylessPref; rfl

/-- Characterization of `IsMemorylessPref`. -/
@[simp, grind =]
theorem isMemorylessPref_iff (pref : FinDist (List T) → FinDist (List T) → Prop) :
    IsMemorylessPref pref ↔
      ∀ (t : T) (A B : FinDist (List T)),
        pref A B ↔ pref (prependTrans t A) (prependTrans t B) :=
  Iff.rfl

/-- If a preference relation satisfies the vNM axioms, Temporal `γ`-Indifference with `γ t₀ = 0`
at some transition `t₀`, and the Memoryless axiom, then it is completely indifferent between all
pairs of history distributions. -/
theorem indiff_all_of_isMemorylessPref_of_gamma_eq_zero
    {pref : FinDist (List T) → FinDist (List T) → Prop} {γ : T → ℝ} (hγ : ∀ t, 0 ≤ γ t)
    (hV : IsVNMPreference pref) (hTemp : IsTemporalGammaIndifferent pref γ hγ)
    (hMem : IsMemorylessPref pref) {t₀ : T} (ht₀ : γ t₀ = 0)
    (A B : FinDist (List T)) : Indiff pref A B := by
  obtain ⟨u, hrep, hu⟩ := exists_utility_of_isVNMPreference hV
  have hEq := (temporalGammaIndifferent_iff_utility_eq hrep hu γ hγ).mp hTemp A B t₀
  rw [ht₀, zero_mul, zero_mul, add_zero, add_zero] at hEq
  have hind_t : Indiff pref (prependTrans t₀ A) (prependTrans t₀ B) :=
    hrep.antisymmRel_iff.mpr hEq
  exact ⟨((isMemorylessPref_iff pref).mp hMem t₀ A B).mpr hind_t.1,
    ((isMemorylessPref_iff pref).mp hMem t₀ B A).mpr hind_t.2⟩

/-! #### Counterexample to the `γ(t) = 0` Boundary Case of Theorem 6.1 -/

/-- Step reward on `Bool × Bool` assigning reward `1` to `(true, true)` and `0` otherwise. -/
def zeroDiscountReward (t : Bool × Bool) : ℝ :=
  if t = (true, true) then 1 else 0

/-- Definitional unfolding of `zeroDiscountReward`. -/
theorem zeroDiscountReward_def (t : Bool × Bool) :
    zeroDiscountReward t = if t = (true, true) then 1 else 0 := by
  unfold zeroDiscountReward; rfl

/-- Identically zero discount factor `γ(t) = 0` on `Bool × Bool`. -/
def zeroDiscountGamma (_ : Bool × Bool) : ℝ := 0

/-- Definitional unfolding of `zeroDiscountGamma`. -/
theorem zeroDiscountGamma_def (t : Bool × Bool) :
    zeroDiscountGamma t = 0 := by
  unfold zeroDiscountGamma; rfl

/-- Expected discounted return on `FinDist (List (Bool × Bool))` under `zeroDiscountReward` and
`zeroDiscountGamma`. -/
noncomputable def zeroDiscountUtility (A : FinDist (List (Bool × Bool))) : ℝ :=
  FinDist.expect (discountedReturn zeroDiscountReward zeroDiscountGamma) A

/-- Definitional unfolding of `zeroDiscountUtility`. -/
theorem zeroDiscountUtility_def (A : FinDist (List (Bool × Bool))) :
    zeroDiscountUtility A =
      FinDist.expect (discountedReturn zeroDiscountReward zeroDiscountGamma) A := by
  unfold zeroDiscountUtility; rfl

/-- Weak preference relation on `FinDist (List (Bool × Bool))` induced by `zeroDiscountUtility`. -/
def zeroDiscountPref (A B : FinDist (List (Bool × Bool))) : Prop :=
  zeroDiscountUtility B ≤ zeroDiscountUtility A

/-- Definitional unfolding of `zeroDiscountPref`. -/
theorem zeroDiscountPref_def (A B : FinDist (List (Bool × Bool))) :
    zeroDiscountPref A B = (zeroDiscountUtility B ≤ zeroDiscountUtility A) := by
  unfold zeroDiscountPref; rfl

/-- Characterization of `zeroDiscountPref`. -/
@[simp, grind =]
theorem zeroDiscountPref_iff (A B : FinDist (List (Bool × Bool))) :
    zeroDiscountPref A B ↔ zeroDiscountUtility B ≤ zeroDiscountUtility A :=
  Iff.rfl

/-- `zeroDiscountUtility` represents `zeroDiscountPref`. -/
theorem representsPref_zeroDiscountPref :
    RepresentsPref zeroDiscountPref zeroDiscountUtility :=
  Order.representsPreference_iff.mpr zeroDiscountPref_iff

/-- `zeroDiscountUtility` is mixture-affine. -/
theorem isMixtureAffine_zeroDiscountUtility :
    IsMixtureAffine zeroDiscountUtility := by
  have hfun : zeroDiscountUtility =
      FinDist.expect (discountedReturn zeroDiscountReward zeroDiscountGamma) :=
    funext zeroDiscountUtility_def
  rw [hfun]
  exact isMixtureAffine_expect (discountedReturn zeroDiscountReward zeroDiscountGamma)

/-- `zeroDiscountPref` satisfies the four vNM rationality axioms (Axioms 1–4). -/
theorem isVNMPreference_zeroDiscountPref :
    IsVNMPreference zeroDiscountPref :=
  isVNMPreference_of_representsPref_of_isMixtureAffine
    representsPref_zeroDiscountPref isMixtureAffine_zeroDiscountUtility

/-- `zeroDiscountPref` satisfies Temporal `γ`-Indifference (Axiom 5) with `γ = 0`. -/
theorem isTemporalGammaIndifferent_zeroDiscountPref :
    IsTemporalGammaIndifferent zeroDiscountPref zeroDiscountGamma
      (fun t ↦ by rw [zeroDiscountGamma_def]) := by
  have hrep : RepresentsPref zeroDiscountPref
      (FinDist.expect (discountedReturn zeroDiscountReward zeroDiscountGamma)) := by
    have hfun : zeroDiscountUtility =
        FinDist.expect (discountedReturn zeroDiscountReward zeroDiscountGamma) :=
      funext zeroDiscountUtility_def
    exact hfun ▸ representsPref_zeroDiscountPref
  exact isTemporalGammaIndifferent_of_representsPref_discountedReturn
    zeroDiscountReward zeroDiscountGamma (fun t ↦ by rw [zeroDiscountGamma_def]) hrep

/-- `zeroDiscountPref` does not satisfy the Memoryless axiom (Axiom 6), because prepending any
transition annihilates future utility differences when `γ = 0`. -/
theorem not_isMemorylessPref_zeroDiscountPref :
    ¬ IsMemorylessPref zeroDiscountPref := by
  intro hMem
  let A : FinDist (List (Bool × Bool)) := FinDist.dirac [(false, false)]
  let B : FinDist (List (Bool × Bool)) := FinDist.dirac [(true, true)]
  have hind : Indiff zeroDiscountPref A B :=
    indiff_all_of_isMemorylessPref_of_gamma_eq_zero (fun t ↦ by rw [zeroDiscountGamma_def])
      isVNMPreference_zeroDiscountPref isTemporalGammaIndifferent_zeroDiscountPref hMem
      (t₀ := (false, false)) (zeroDiscountGamma_def (false, false)) A B
  have huEq : zeroDiscountUtility A = zeroDiscountUtility B :=
    representsPref_zeroDiscountPref.antisymmRel_iff.mp hind
  have huA : zeroDiscountUtility A = 0 := by
    rw [zeroDiscountUtility_def, FinDist.expect_dirac, discountedReturn_singleton,
      zeroDiscountReward_def]
    simp
  have huB : zeroDiscountUtility B = 1 := by
    rw [zeroDiscountUtility_def, FinDist.expect_dirac, discountedReturn_singleton,
      zeroDiscountReward_def]
    simp
  linarith

/-- **Counterexample to Theorem 6.1 at `γ(t) = 0`**:
On the finite observation-action space `Bool × Bool`, `zeroDiscountPref` satisfies
`γ(t) ∈ [0, 1] ⊆ ℝ_{≥ 0}`, the four vNM rationality axioms (Axioms 1–4), and Temporal
`γ`-Indifference (Axiom 5), yet violates the Memoryless axiom (Axiom 6). -/
theorem memoryless_counterexample_gamma_eq_zero :
    (∀ t, 0 ≤ zeroDiscountGamma t ∧ zeroDiscountGamma t ≤ 1) ∧
      IsVNMPreference zeroDiscountPref ∧
      IsTemporalGammaIndifferent zeroDiscountPref zeroDiscountGamma
        (fun t ↦ by rw [zeroDiscountGamma_def]) ∧
      ¬ IsMemorylessPref zeroDiscountPref :=
  ⟨fun t ↦ by rw [zeroDiscountGamma_def]; exact ⟨le_rfl, zero_le_one⟩,
    isVNMPreference_zeroDiscountPref,
    isTemporalGammaIndifferent_zeroDiscountPref,
    not_isMemorylessPref_zeroDiscountPref⟩

/-! #### Repaired Theorem 6.1 with Strictly Positive Discount `γ(t) > 0` -/

/-- **Theorem 6.1** (, repaired with `γ(t) > 0` matching Appendix B
line 786):
A binary preference relation `pref` on `FinDist (List T)` satisfies the vNM axioms (Axioms 1–4) and
Temporal `γ`-Indifference (Axiom 5) for some strictly positive discount function `γ : T → ℝ_{> 0}`
if and only if `pref` satisfies the vNM axioms (Axioms 1–4) and the Memoryless axiom (Axiom 6). -/
theorem memoryless_iff_temporalGammaIndifferent_pos
    {pref : FinDist (List T) → FinDist (List T) → Prop} :
    (∃ (γ : T → ℝ) (hγ : ∀ t, 0 ≤ γ t),
      (∀ t, 0 < γ t) ∧ IsVNMPreference pref ∧ IsTemporalGammaIndifferent pref γ hγ) ↔
      (IsVNMPreference pref ∧ IsMemorylessPref pref) := by
  constructor
  · rintro ⟨γ, hγ, hγ_pos, hV, hTemp⟩
    refine ⟨hV, ?_⟩
    obtain ⟨u, hrep, hu⟩ := exists_utility_of_isVNMPreference hV
    have hUtilEq := (temporalGammaIndifferent_iff_utility_eq hrep hu γ hγ).mp hTemp
    have hrep_iff := Order.representsPreference_iff.mp hrep
    rw [isMemorylessPref_iff]
    intro t A B
    rw [hrep_iff A B, hrep_iff (prependTrans t A) (prependTrans t B)]
    have hdiff : u (prependTrans t A) - u (prependTrans t B) = γ t * (u A - u B) := by
      linarith [hUtilEq A B t]
    have hpos : 0 < γ t := hγ_pos t
    constructor
    · intro hle
      have hmul : 0 ≤ γ t * (u A - u B) := mul_nonneg hpos.le (sub_nonneg.mpr hle)
      linarith
    · intro hle
      have hmul : γ t * u B ≤ γ t * u A := by linarith
      exact le_of_mul_le_mul_left hmul hpos
  · rintro ⟨hV, hMem⟩
    obtain ⟨u, hrep, hu⟩ := exists_utility_of_isVNMPreference hV
    have hrep_iff := Order.representsPreference_iff.mp hrep
    have hMem_iff := (isMemorylessPref_iff pref).mp hMem
    have hex : ∀ t : T, ∃ (r_t γ_t : ℝ), 0 < γ_t ∧
        ∀ A : FinDist (List T), u (prependTrans t A) = r_t + γ_t * u A := by
      intro t
      have hu_t : IsMixtureAffine (fun A ↦ u (prependTrans t A)) := hu.comp_prependTrans t
      have hse : StrategicallyEquivalent (fun A ↦ u (prependTrans t A)) u := by
        dsimp only [StrategicallyEquivalent]
        rw [GameTheory.strategicallyEquivalent_iff]
        intro A B
        rw [← hrep_iff B A, hMem_iff t B A, hrep_iff (prependTrans t B) (prependTrans t A)]
      exact (strategicallyEquivalent_iff_exists_pos_affine hu_t hu).mp hse
    choose r γ hγ_pos haff using hex
    have hγ : ∀ t, 0 ≤ γ t := fun t ↦ (hγ_pos t).le
    refine ⟨γ, hγ, hγ_pos, hV, ?_⟩
    rw [temporalGammaIndifferent_iff_utility_eq hrep hu γ hγ]
    intro A B t
    rw [haff t A, haff t B]
    ring

end Memoryless

/-! ### Section 6.1 & Appendix B: Axiom 7 (Additivity), Lemma 9.2, and Theorem 6.2 -/

section Additivity

variable {T : Type*}

/-- **Axiom 7** (Additivity; Shakerinava & Ravanbakhsh, 2022, ):
For all history prefixes `h₁, h₂ : List T`, distributions `A, B, C, D : FinDist (List T)`, and
mixture weights `p ∈ [0, 1]`,
`p (h₁ · A) + (1 - p) C ≿ p (h₁ · B) + (1 - p) D ↔ p (h₂ · A) + (1 - p) C ≿ p (h₂ · B) + (1 - p) D`.
-/
def IsAdditivePref (pref : FinDist (List T) → FinDist (List T) → Prop) : Prop :=
  ∀ (h₁ h₂ : List T) (A B C D : FinDist (List T)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
    pref (FinDist.mix p hp0 hp1 (prependHist h₁ A) C)
      (FinDist.mix p hp0 hp1 (prependHist h₁ B) D) ↔
    pref (FinDist.mix p hp0 hp1 (prependHist h₂ A) C)
      (FinDist.mix p hp0 hp1 (prependHist h₂ B) D)

/-- Definitional unfolding of `IsAdditivePref`. -/
theorem isAdditivePref_def (pref : FinDist (List T) → FinDist (List T) → Prop) :
    IsAdditivePref pref =
      (∀ (h₁ h₂ : List T) (A B C D : FinDist (List T)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
        pref (FinDist.mix p hp0 hp1 (prependHist h₁ A) C)
          (FinDist.mix p hp0 hp1 (prependHist h₁ B) D) ↔
        pref (FinDist.mix p hp0 hp1 (prependHist h₂ A) C)
          (FinDist.mix p hp0 hp1 (prependHist h₂ B) D)) := by
  unfold IsAdditivePref; rfl

/-- Characterization of `IsAdditivePref`. -/
@[simp, grind =]
theorem isAdditivePref_iff (pref : FinDist (List T) → FinDist (List T) → Prop) :
    IsAdditivePref pref ↔
      ∀ (h₁ h₂ : List T) (A B C D : FinDist (List T)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
        pref (FinDist.mix p hp0 hp1 (prependHist h₁ A) C)
          (FinDist.mix p hp0 hp1 (prependHist h₁ B) D) ↔
        pref (FinDist.mix p hp0 hp1 (prependHist h₂ A) C)
          (FinDist.mix p hp0 hp1 (prependHist h₂ B) D) :=
  Iff.rfl

/-- Single-transition specialization of Additivity used in Appendix B (lines 891–919), restricting
prefixes to single transitions `t₁, t₂ : T`. -/
def IsSingleStepAdditivePref (pref : FinDist (List T) → FinDist (List T) → Prop) : Prop :=
  ∀ (t₁ t₂ : T) (A B C D : FinDist (List T)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
    pref (FinDist.mix p hp0 hp1 (prependTrans t₁ A) C)
      (FinDist.mix p hp0 hp1 (prependTrans t₁ B) D) ↔
    pref (FinDist.mix p hp0 hp1 (prependTrans t₂ A) C)
      (FinDist.mix p hp0 hp1 (prependTrans t₂ B) D)

/-- Definitional unfolding of `IsSingleStepAdditivePref`. -/
theorem isSingleStepAdditivePref_def (pref : FinDist (List T) → FinDist (List T) → Prop) :
    IsSingleStepAdditivePref pref =
      (∀ (t₁ t₂ : T) (A B C D : FinDist (List T)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
        pref (FinDist.mix p hp0 hp1 (prependTrans t₁ A) C)
          (FinDist.mix p hp0 hp1 (prependTrans t₁ B) D) ↔
        pref (FinDist.mix p hp0 hp1 (prependTrans t₂ A) C)
          (FinDist.mix p hp0 hp1 (prependTrans t₂ B) D)) := by
  unfold IsSingleStepAdditivePref; rfl

/-- Characterization of `IsSingleStepAdditivePref`. -/
@[simp, grind =]
theorem isSingleStepAdditivePref_iff (pref : FinDist (List T) → FinDist (List T) → Prop) :
    IsSingleStepAdditivePref pref ↔
      ∀ (t₁ t₂ : T) (A B C D : FinDist (List T)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
        pref (FinDist.mix p hp0 hp1 (prependTrans t₁ A) C)
          (FinDist.mix p hp0 hp1 (prependTrans t₁ B) D) ↔
        pref (FinDist.mix p hp0 hp1 (prependTrans t₂ A) C)
          (FinDist.mix p hp0 hp1 (prependTrans t₂ B) D) :=
  Iff.rfl

/-- The full Additivity axiom (`IsAdditivePref`) implies its single-transition specialization
(`IsSingleStepAdditivePref`) by taking `h₁ = [t₁]` and `h₂ = [t₂]`. -/
theorem IsAdditivePref.isSingleStepAdditivePref
    {pref : FinDist (List T) → FinDist (List T) → Prop} (hAdd : IsAdditivePref pref) :
    IsSingleStepAdditivePref pref := by
  rw [isSingleStepAdditivePref_iff]
  intro t₁ t₂ A B C D p hp0 hp1
  simpa only [prependHist_singleton] using
    (isAdditivePref_iff pref).mp hAdd [t₁] [t₂] A B C D p hp0 hp1

/-- Under Temporal `γ`-Indifference with `γ = 1`, any representing mixture-affine utility
functional `u` preserves utility differences under prepending a single transition:
`u (prependTrans t A) - u (prependTrans t B) = u A - u B`. -/
theorem utility_sub_prependTrans_of_gamma_one
    {pref : FinDist (List T) → FinDist (List T) → Prop} {u : FinDist (List T) → ℝ}
    (hrep : RepresentsPref pref u) (hu : IsMixtureAffine u)
    (hTemp : IsTemporalGammaIndifferent pref (fun _ : T ↦ 1) (fun _ ↦ zero_le_one))
    (t : T) (A B : FinDist (List T)) :
    u (prependTrans t A) - u (prependTrans t B) = u A - u B := by
  have hEq :=
    (temporalGammaIndifferent_iff_utility_eq hrep hu (fun _ : T ↦ 1) (fun _ ↦ zero_le_one)).mp
      hTemp A B t
  linarith

/-- Under Temporal `γ`-Indifference with `γ = 1`, any representing mixture-affine utility
functional `u` preserves utility differences under prepending any finite history `h : List T`:
`u (prependHist h A) - u (prependHist h B) = u A - u B`. -/
theorem utility_sub_prependHist_of_gamma_one
    {pref : FinDist (List T) → FinDist (List T) → Prop} {u : FinDist (List T) → ℝ}
    (hrep : RepresentsPref pref u) (hu : IsMixtureAffine u)
    (hTemp : IsTemporalGammaIndifferent pref (fun _ : T ↦ 1) (fun _ ↦ zero_le_one))
    (h : List T) (A B : FinDist (List T)) :
    u (prependHist h A) - u (prependHist h B) = u A - u B := by
  induction h with
  | nil => simp
  | cons t hs ih =>
    rw [prependHist_cons, prependHist_cons,
      utility_sub_prependTrans_of_gamma_one hrep hu hTemp t, ih]

/-- **Lemma 9.2** (, Appendix B lines 933–964):
If a preference relation `pref` satisfies the vNM axioms (Axioms 1–4) and Temporal `γ`-Indifference
with `γ = 1`, then for any transitions `t, t' : T` and distributions `A, X : FinDist (List T)`,
`(1 / 2) (t · A) + (1 / 2) (t' · X) ~ (1 / 2) (t' · A) + (1 / 2) (t · X)`. -/
theorem indiff_mix_prependTrans_swap
    {pref : FinDist (List T) → FinDist (List T) → Prop}
    (hV : IsVNMPreference pref)
    (hTemp : IsTemporalGammaIndifferent pref (fun _ : T ↦ 1) (fun _ ↦ zero_le_one))
    (t t' : T) (A X : FinDist (List T)) :
    Indiff pref
      (FinDist.mix (1 / 2) (by norm_num) (by norm_num) (prependTrans t A) (prependTrans t' X))
      (FinDist.mix (1 / 2) (by norm_num) (by norm_num) (prependTrans t' A) (prependTrans t X)) := by
  obtain ⟨u, hrep, hu⟩ := exists_utility_of_isVNMPreference hV
  rw [indiff_iff, Order.representsPreference_iff.mp hrep,
    Order.representsPreference_iff.mp hrep, and_comm, ← le_antisymm_iff,
    isMixtureAffine_iff_binary.mp hu (1 / 2) (by norm_num) (by norm_num),
    isMixtureAffine_iff_binary.mp hu (1 / 2) (by norm_num) (by norm_num)]
  have ht := utility_sub_prependTrans_of_gamma_one hrep hu hTemp t A X
  have ht' := utility_sub_prependTrans_of_gamma_one hrep hu hTemp t' A X
  linarith

/-- History-prefix generalization of **Lemma 9.2**:
If `pref` satisfies the vNM axioms and Temporal `γ`-Indifference with `γ = 1`, then for any finite
histories `h₁, h₂ : List T` and distributions `A, X : FinDist (List T)`,
`(1 / 2) (h₁ · A) + (1 / 2) (h₂ · X) ~ (1 / 2) (h₂ · A) + (1 / 2) (h₁ · X)`. -/
theorem indiff_mix_prependHist_swap
    {pref : FinDist (List T) → FinDist (List T) → Prop}
    (hV : IsVNMPreference pref)
    (hTemp : IsTemporalGammaIndifferent pref (fun _ : T ↦ 1) (fun _ ↦ zero_le_one))
    (h₁ h₂ : List T) (A X : FinDist (List T)) :
    Indiff pref
      (FinDist.mix (1 / 2) (by norm_num) (by norm_num) (prependHist h₁ A) (prependHist h₂ X))
      (FinDist.mix (1 / 2) (by norm_num) (by norm_num) (prependHist h₂ A) (prependHist h₁ X)) := by
  obtain ⟨u, hrep, hu⟩ := exists_utility_of_isVNMPreference hV
  rw [indiff_iff, Order.representsPreference_iff.mp hrep,
    Order.representsPreference_iff.mp hrep, and_comm, ← le_antisymm_iff,
    isMixtureAffine_iff_binary.mp hu (1 / 2) (by norm_num) (by norm_num),
    isMixtureAffine_iff_binary.mp hu (1 / 2) (by norm_num) (by norm_num)]
  have hh₁ := utility_sub_prependHist_of_gamma_one hrep hu hTemp h₁ A X
  have hh₂ := utility_sub_prependHist_of_gamma_one hrep hu hTemp h₂ A X
  linarith

/-- As shown in Appendix B (lines 920–928), any preference relation satisfying Independence and
Additivity also satisfies the Memoryless axiom (by instantiating Additivity with `h₁ = [t]`,
`h₂ = []`, `C = D`, and `p = 1 / 2`). -/
theorem isMemorylessPref_of_isIndependentPref_of_isAdditivePref
    {pref : FinDist (List T) → FinDist (List T) → Prop}
    (hIndep : IsIndependentPref pref) (hAdd : IsAdditivePref pref) :
    IsMemorylessPref pref := by
  rw [isMemorylessPref_iff]
  intro t A B
  have hInd := GameTheory.isIndependentPref_iff.mp hIndep
  have h1 := hInd A B A (1 / 2) (by norm_num) (by norm_num)
  have h2 := hInd (prependTrans t A) (prependTrans t B) A (1 / 2) (by norm_num) (by norm_num)
  have hAdd_inst :=
    (isAdditivePref_iff pref).mp hAdd [t] [] A B A A (1 / 2) (by norm_num) (by norm_num)
  simp only [prependHist_singleton, prependHist_nil] at hAdd_inst
  exact h1.trans (hAdd_inst.symm.trans h2.symm)

/-- **Theorem 6.2** (`\additivitytheorem`, Section 6.1 lines 518–520 and Appendix B lines 885–931):
A binary preference relation `pref` on `FinDist (List T)` satisfies the vNM axioms (Axioms 1–4) and
Temporal `γ`-Indifference (Axiom 5) with `γ(t) = 1` if and only if `pref` satisfies the vNM axioms
(Axioms 1–4) and the Additivity axiom (Axiom 7). -/
theorem additivity_iff_temporalGammaIndifferent_const_one
    {pref : FinDist (List T) → FinDist (List T) → Prop} :
    (IsVNMPreference pref ∧
      IsTemporalGammaIndifferent pref (fun _ : T ↦ 1) (fun _ ↦ zero_le_one)) ↔
      (IsVNMPreference pref ∧ IsAdditivePref pref) := by
  constructor
  · rintro ⟨hV, hTemp⟩
    refine ⟨hV, ?_⟩
    obtain ⟨u, hrep, hu⟩ := exists_utility_of_isVNMPreference hV
    have hrep_iff := Order.representsPreference_iff.mp hrep
    have hu_mix := isMixtureAffine_iff_binary.mp hu
    rw [isAdditivePref_iff]
    intro h₁ h₂ A B C D p hp0 hp1
    rw [hrep_iff, hrep_iff, hu_mix, hu_mix, hu_mix, hu_mix]
    have hh₁ := utility_sub_prependHist_of_gamma_one hrep hu hTemp h₁ A B
    have hh₂ := utility_sub_prependHist_of_gamma_one hrep hu hTemp h₂ A B
    constructor <;> intro hle <;> nlinarith
  · rintro ⟨hV, hAdd⟩
    refine ⟨hV, ?_⟩
    have hComp : IsCompletePref pref := ((isVNMPreference_iff_four_axioms pref).mp hV).1
    rw [isTemporalGammaIndifferent_iff]
    have hhalf_symm : ∀ X Y : FinDist (List T),
        FinDist.mix (1 / ((1 : ℝ) + 1)) (inv_add_one_nonneg zero_le_one)
          (inv_add_one_le_one zero_le_one) X Y =
        FinDist.mix (1 / ((1 : ℝ) + 1)) (inv_add_one_nonneg zero_le_one)
          (inv_add_one_le_one zero_le_one) Y X := by
      intro X Y
      ext h
      simp only [FinDist.mix_weights]
      ring
    have hpref_dir : ∀ (A B : FinDist (List T)) (t : T),
        pref
          (FinDist.mix (1 / ((1 : ℝ) + 1)) (inv_add_one_nonneg zero_le_one)
            (inv_add_one_le_one zero_le_one) (prependTrans t A) B)
          (FinDist.mix (1 / ((1 : ℝ) + 1)) (inv_add_one_nonneg zero_le_one)
            (inv_add_one_le_one zero_le_one) (prependTrans t B) A) := by
      intro A B t
      have hAdd_inst :=
        (isAdditivePref_iff pref).mp hAdd [t] [] A B B A (1 / ((1 : ℝ) + 1))
          (inv_add_one_nonneg zero_le_one) (inv_add_one_le_one zero_le_one)
      simp only [prependHist_singleton, prependHist_nil] at hAdd_inst
      apply hAdd_inst.mpr
      rw [hhalf_symm A B]
      exact hComp.refl _
    intro A B t
    exact ⟨hpref_dir A B t, hpref_dir B A t⟩

/-! #### Insufficiency of Single-Step Additivity Without the Empty History `ε = []` -/

/-- Any preference relation represented by expected discounted return with a constant discount
factor `γ = fun _ ↦ c` (for arbitrary `c : ℝ` and arbitrary step reward `r : T → ℝ`) satisfies the
single-transition Additivity condition `IsSingleStepAdditivePref`, because
`u (t · A) - u (t · B) = c * (u A - u B)` is independent of the single transition `t`. -/
theorem singleStepAdditive_of_const_discount_zero_reward
    {pref : FinDist (List T) → FinDist (List T) → Prop} (r : T → ℝ) (c : ℝ)
    (hrep : RepresentsPref pref (FinDist.expect (discountedReturn r (fun _ ↦ c)))) :
    IsSingleStepAdditivePref pref := by
  let u := FinDist.expect (discountedReturn r (fun _ ↦ c))
  have hrep_iff : ∀ X Y, pref X Y ↔ u Y ≤ u X := Order.representsPreference_iff.mp hrep
  have hu_mix : ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X Y : FinDist (List T)),
      u (FinDist.mix p hp0 hp1 X Y) = p * u X + (1 - p) * u Y :=
    isMixtureAffine_iff_binary.mp (isMixtureAffine_expect (discountedReturn r (fun _ ↦ c)))
  have hsub : ∀ (t : T) (A B : FinDist (List T)),
      u (prependTrans t A) - u (prependTrans t B) = c * (u A - u B) := by
    intro t A B
    dsimp only [u]
    rw [expect_discountedReturn_prependTrans, expect_discountedReturn_prependTrans]
    ring
  rw [isSingleStepAdditivePref_iff]
  intro t₁ t₂ A B C D p hp0 hp1
  rw [hrep_iff, hrep_iff, hu_mix, hu_mix, hu_mix, hu_mix]
  have ht₁ := hsub t₁ A B
  have ht₂ := hsub t₂ A B
  constructor <;> intro hle <;> nlinarith

/-- Constant discount factor `γ(t) = 1 / 2` on `Bool × Bool`. -/
noncomputable def halfDiscountGamma (_ : Bool × Bool) : ℝ := 1 / 2

/-- Definitional unfolding of `halfDiscountGamma`. -/
theorem halfDiscountGamma_def (t : Bool × Bool) :
    halfDiscountGamma t = 1 / 2 := by
  unfold halfDiscountGamma; rfl

/-- Expected discounted return on `FinDist (List (Bool × Bool))` with step reward
`zeroDiscountReward` and constant discount `halfDiscountGamma = 1 / 2`. -/
noncomputable def halfDiscountUtility (A : FinDist (List (Bool × Bool))) : ℝ :=
  FinDist.expect (discountedReturn zeroDiscountReward halfDiscountGamma) A

/-- Definitional unfolding of `halfDiscountUtility`. -/
theorem halfDiscountUtility_def (A : FinDist (List (Bool × Bool))) :
    halfDiscountUtility A =
      FinDist.expect (discountedReturn zeroDiscountReward halfDiscountGamma) A := by
  unfold halfDiscountUtility; rfl

/-- Weak preference relation on `FinDist (List (Bool × Bool))` induced by `halfDiscountUtility`. -/
def halfDiscountPref (A B : FinDist (List (Bool × Bool))) : Prop :=
  halfDiscountUtility B ≤ halfDiscountUtility A

/-- Definitional unfolding of `halfDiscountPref`. -/
theorem halfDiscountPref_def (A B : FinDist (List (Bool × Bool))) :
    halfDiscountPref A B = (halfDiscountUtility B ≤ halfDiscountUtility A) := by
  unfold halfDiscountPref; rfl

/-- Characterization of `halfDiscountPref`. -/
@[simp, grind =]
theorem halfDiscountPref_iff (A B : FinDist (List (Bool × Bool))) :
    halfDiscountPref A B ↔ halfDiscountUtility B ≤ halfDiscountUtility A :=
  Iff.rfl

/-- `halfDiscountUtility` represents `halfDiscountPref`. -/
theorem representsPref_halfDiscountPref :
    RepresentsPref halfDiscountPref halfDiscountUtility :=
  Order.representsPreference_iff.mpr halfDiscountPref_iff

/-- `halfDiscountPref` satisfies the four vNM rationality axioms and `IsSingleStepAdditivePref`,
yet violates Temporal `γ`-Indifference for `γ = 1` (and hence violates `IsAdditivePref`). -/
theorem not_temporalGammaIndifferent_one_of_half_discount :
    IsVNMPreference halfDiscountPref ∧
      IsSingleStepAdditivePref halfDiscountPref ∧
      ¬ IsTemporalGammaIndifferent halfDiscountPref (fun _ ↦ 1) (fun _ ↦ zero_le_one) ∧
      ¬ IsAdditivePref halfDiscountPref := by
  have hγ_eq : halfDiscountGamma = fun _ ↦ (1 / 2 : ℝ) := funext halfDiscountGamma_def
  have hu_eq : halfDiscountUtility =
      FinDist.expect (discountedReturn zeroDiscountReward (fun _ ↦ (1 / 2 : ℝ))) := by
    funext A
    rw [halfDiscountUtility_def, hγ_eq]
  have hu_aff : IsMixtureAffine halfDiscountUtility := by
    rw [hu_eq]
    exact isMixtureAffine_expect (discountedReturn zeroDiscountReward (fun _ ↦ (1 / 2 : ℝ)))
  have hV : IsVNMPreference halfDiscountPref :=
    isVNMPreference_of_representsPref_of_isMixtureAffine representsPref_halfDiscountPref hu_aff
  have hrep_exp : RepresentsPref halfDiscountPref
      (FinDist.expect (discountedReturn zeroDiscountReward (fun _ ↦ (1 / 2 : ℝ)))) :=
    hu_eq ▸ representsPref_halfDiscountPref
  have hSingle : IsSingleStepAdditivePref halfDiscountPref :=
    singleStepAdditive_of_const_discount_zero_reward zeroDiscountReward (1 / 2) hrep_exp
  have hNotTemp :
      ¬ IsTemporalGammaIndifferent halfDiscountPref (fun _ ↦ 1) (fun _ ↦ zero_le_one) := by
    intro hTemp
    let A : FinDist (List (Bool × Bool)) := FinDist.dirac [(true, true)]
    let B : FinDist (List (Bool × Bool)) := FinDist.dirac []
    have hEq :=
      utility_sub_prependTrans_of_gamma_one representsPref_halfDiscountPref hu_aff
        hTemp (false, false) A B
    have huA : halfDiscountUtility A = 1 := by
      rw [halfDiscountUtility_def, FinDist.expect_dirac, discountedReturn_singleton,
        zeroDiscountReward_def]
      simp
    have huB : halfDiscountUtility B = 0 := by
      rw [halfDiscountUtility_def, FinDist.expect_dirac, discountedReturn_nil]
    have hutA : halfDiscountUtility (prependTrans (false, false) A) = 1 / 2 := by
      rw [halfDiscountUtility_def, prependTrans_dirac, FinDist.expect_dirac,
        discountedReturn_cons, discountedReturn_singleton, zeroDiscountReward_def,
        zeroDiscountReward_def, halfDiscountGamma_def]
      norm_num
    have hutB : halfDiscountUtility (prependTrans (false, false) B) = 0 := by
      rw [halfDiscountUtility_def, prependTrans_dirac, FinDist.expect_dirac,
        discountedReturn_singleton, zeroDiscountReward_def]
      simp
    linarith
  have hNotAdd : ¬ IsAdditivePref halfDiscountPref := by
    intro hAdd
    exact hNotTemp
      ((additivity_iff_temporalGammaIndifferent_const_one.mpr ⟨hV, hAdd⟩).2)
  exact ⟨hV, hSingle, hNotTemp, hNotAdd⟩

end Additivity

end Papers.arxiv_2212_10420

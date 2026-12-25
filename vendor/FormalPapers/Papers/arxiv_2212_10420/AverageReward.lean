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

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2212_10420.Foundations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Preferences in the Average Reward Setting

Formalization of Section 10 (*Preferences in the Average Reward Setting*) of Bowling, Martin, Abel,
and Dabney, *Settling the Reward Hypothesis* (`arXiv:2212.10420v2`,
`icml_paper.tex`).

## Main declarations

- `HasAverageReward`, `HasAverageReward.unique`, `eventually_lt_of_tendsto_div_lt`,
  `exists_nStepValue_lt_of_hasAverageReward_lt`, `policyPrefReward_of_hasAverageReward_lt`,
  `not_policyPrefReward_of_hasAverageReward_lt`: average reward definition, uniqueness, and
  Proposition 10.1.
- `centeredReturn`, `centeredReturn_eq_discountedReturn_sub_length`,
  `expect_centeredReturn_inducedHistDist`: centered cumulative returns and the expectation
  decomposition `E[∑ (R_i - μ)] = V^π_n - n * μ`.
- `HasBiasValue`, `hasBiasValue_iff_tendsto_sub`, `HasBiasValue.unique`,
  `HasBiasValue.hasAverageReward`: bias value (Definition 2), its `V^π_n - n * μ` reformulation,
  uniqueness, and the implication that existence of a bias value implies existence of the
  corresponding average reward.
- `eventually_lt_of_tendsto_sub_lt`, `exists_nStepValue_lt_of_hasBiasValue_lt`,
  `policyPrefReward_of_hasBiasValue_lt`, `not_policyPrefReward_of_hasBiasValue_lt`:
  Proposition 10.2 (`\biasoptimal`, bias-optimal asymptotic dominance).
- `nStepValue_succ_of_const_one`, `nStepValue_eq_mul_of_step_expect_eq`,
  `hasAverageReward_and_hasBiasValue_zero_of_step_expect_eq`,
  `exists_policies_with_distinct_averageReward_and_biasValue`: undiscounted one-step recursion
  and non-vacuity witness with policies exhibiting distinct average rewards and distinct bias
  values.

## Source correspondence

Corresponds to `icml_paper.tex` (`arXiv:2212.10420v2`), Section 10
(lines 967–1038):
- Proposition 10.1 (, lines 971–995): `HasAverageReward`,
  `eventually_lt_of_tendsto_div_lt`, `exists_nStepValue_lt_of_hasAverageReward_lt`,
  `policyPrefReward_of_hasAverageReward_lt`, `not_policyPrefReward_of_hasAverageReward_lt`.
- Definition 2 (Bias Value, lines 997–1002): `centeredReturn`,
  `expect_centeredReturn_inducedHistDist`, `HasBiasValue`, `hasBiasValue_iff_tendsto_sub`,
  `HasBiasValue.hasAverageReward`.
- Proposition 10.2 (`\biasoptimal`, lines 1003–1038): `eventually_lt_of_tendsto_sub_lt`,
  `exists_nStepValue_lt_of_hasBiasValue_lt`, `policyPrefReward_of_hasBiasValue_lt`,
  `not_policyPrefReward_of_hasBiasValue_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_10420

section AverageReward

variable {O A : Type*}

/-- Policy `π` in environment `e` with reward function `r` has average reward `μ` if the
undiscounted (`γ ≡ 1`) `n`-step value per step `V^π_n / n` converges to `μ` as `n → ∞`. -/
def HasAverageReward (e : Environment O A) (π : Policy O A) (r : O × A → ℝ) (μ : ℝ) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ nStepValue e π r (fun _ ↦ 1) n / (n : ℝ)) Filter.atTop (nhds μ)

/-- Definitional unfolding of `HasAverageReward`. -/
theorem hasAverageReward_def (e : Environment O A) (π : Policy O A) (r : O × A → ℝ) (μ : ℝ) :
    HasAverageReward e π r μ =
      Filter.Tendsto (fun n : ℕ ↦ nStepValue e π r (fun _ ↦ 1) n / (n : ℝ))
        Filter.atTop (nhds μ) := by
  unfold HasAverageReward; rfl

/-- Characterization of `HasAverageReward`. -/
@[simp, grind =]
theorem hasAverageReward_iff (e : Environment O A) (π : Policy O A) (r : O × A → ℝ) (μ : ℝ) :
    HasAverageReward e π r μ ↔
      Filter.Tendsto (fun n : ℕ ↦ nStepValue e π r (fun _ ↦ 1) n / (n : ℝ))
        Filter.atTop (nhds μ) :=
  Iff.rfl

/-- The average reward of a policy, when it exists, is unique. -/
theorem HasAverageReward.unique {e : Environment O A} {π : Policy O A} {r : O × A → ℝ}
    {μ₁ μ₂ : ℝ} (h₁ : HasAverageReward e π r μ₁) (h₂ : HasAverageReward e π r μ₂) :
    μ₁ = μ₂ :=
  tendsto_nhds_unique ((hasAverageReward_iff e π r μ₁).mp h₁)
    ((hasAverageReward_iff e π r μ₂).mp h₂)

/-- Sequence-level core of Proposition 10.1: if `V_A n / n → μ_A`
and `V_B n / n → μ_B` with `μ_B < μ_A`, then eventually `V_B n < V_A n`. -/
theorem eventually_lt_of_tendsto_div_lt {V_A V_B : ℕ → ℝ} {μ_A μ_B : ℝ}
    (hA : Filter.Tendsto (fun n : ℕ ↦ V_A n / (n : ℝ)) Filter.atTop (nhds μ_A))
    (hB : Filter.Tendsto (fun n : ℕ ↦ V_B n / (n : ℝ)) Filter.atTop (nhds μ_B))
    (hμ : μ_B < μ_A) :
    ∃ N : ℕ, ∀ n ≥ N, V_B n < V_A n := by
  have hmidA : (μ_A + μ_B) / 2 < μ_A := by linarith
  have hmidB : μ_B < (μ_A + μ_B) / 2 := by linarith
  have hA_ev : ∀ᶠ n : ℕ in Filter.atTop, (μ_A + μ_B) / 2 < V_A n / (n : ℝ) :=
    (tendsto_order.mp hA).1 ((μ_A + μ_B) / 2) hmidA
  have hB_ev : ∀ᶠ n : ℕ in Filter.atTop, V_B n / (n : ℝ) < (μ_A + μ_B) / 2 :=
    (tendsto_order.mp hB).2 ((μ_A + μ_B) / 2) hmidB
  obtain ⟨N_A, hN_A⟩ := Filter.eventually_atTop.mp hA_ev
  obtain ⟨N_B, hN_B⟩ := Filter.eventually_atTop.mp hB_ev
  refine ⟨max (max N_A N_B) 1, fun n hn ↦ ?_⟩
  have hn_NA : N_A ≤ n := le_trans (le_trans (le_max_left N_A N_B) (le_max_left _ 1)) hn
  have hn_NB : N_B ≤ n := le_trans (le_trans (le_max_right N_A N_B) (le_max_left _ 1)) hn
  have hn_one : 1 ≤ n := le_trans (le_max_right (max N_A N_B) 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : V_B n / (n : ℝ) < V_A n / (n : ℝ) := lt_trans (hN_B n hn_NB) (hN_A n hn_NA)
  exact (div_lt_div_iff_of_pos_right hn_pos).mp hdiv

/-- Proposition 10.1: for any two policies `π_A, π_B` whose average
rewards `μ_A, μ_B` exist with `μ_B < μ_A`, there exists a horizon `N` such that for all `n ≥ N`,
the undiscounted `n`-step value of `π_A` strictly exceeds that of `π_B`. -/
theorem exists_nStepValue_lt_of_hasAverageReward_lt {e : Environment O A} {r : O × A → ℝ}
    {π_A π_B : Policy O A} {μ_A μ_B : ℝ}
    (hA : HasAverageReward e π_A r μ_A) (hB : HasAverageReward e π_B r μ_B) (hμ : μ_B < μ_A) :
    ∃ N : ℕ, ∀ n ≥ N,
      nStepValue e π_B r (fun _ ↦ 1) n < nStepValue e π_A r (fun _ ↦ 1) n :=
  eventually_lt_of_tendsto_div_lt
    ((hasAverageReward_iff e π_A r μ_A).mp hA)
    ((hasAverageReward_iff e π_B r μ_B).mp hB)
    hμ

/-- Under the hypotheses of Proposition 10.1 (`μ_B < μ_A`), `π_A` is weakly preferred to `π_B`
under undiscounted reward preference `PolicyPrefReward`. -/
theorem policyPrefReward_of_hasAverageReward_lt {e : Environment O A} {r : O × A → ℝ}
    {π_A π_B : Policy O A} {μ_A μ_B : ℝ}
    (hA : HasAverageReward e π_A r μ_A) (hB : HasAverageReward e π_B r μ_B) (hμ : μ_B < μ_A) :
    PolicyPrefReward e r (fun _ ↦ 1) π_A π_B := by
  rw [policyPrefReward_iff]
  obtain ⟨N, hN⟩ := exists_nStepValue_lt_of_hasAverageReward_lt hA hB hμ
  exact ⟨N, fun n hn ↦ (hN n hn).le⟩

/-- Under the hypotheses of Proposition 10.1 (`μ_B < μ_A`), `π_B` is not weakly preferred to `π_A`
under undiscounted reward preference `PolicyPrefReward`. -/
theorem not_policyPrefReward_of_hasAverageReward_lt {e : Environment O A} {r : O × A → ℝ}
    {π_A π_B : Policy O A} {μ_A μ_B : ℝ}
    (hA : HasAverageReward e π_A r μ_A) (hB : HasAverageReward e π_B r μ_B) (hμ : μ_B < μ_A) :
    ¬ PolicyPrefReward e r (fun _ ↦ 1) π_B π_A := by
  rw [policyPrefReward_iff]
  rintro ⟨N₁, hN₁⟩
  obtain ⟨N₂, hN₂⟩ := exists_nStepValue_lt_of_hasAverageReward_lt hA hB hμ
  have hle := hN₁ (max N₁ N₂) (le_max_left N₁ N₂)
  have hlt := hN₂ (max N₁ N₂) (le_max_right N₁ N₂)
  linarith

/-- Centered cumulative return along a finite history `h` relative to average reward `μ`,
equal to `∑_{i=1}^{|h|} (r(O_i, A_i) - μ)`. -/
def centeredReturn (r : O × A → ℝ) (μ : ℝ) (h : List (O × A)) : ℝ :=
  discountedReturn (fun t ↦ r t - μ) (fun _ ↦ 1) h

/-- Definitional unfolding of `centeredReturn`. -/
theorem centeredReturn_def (r : O × A → ℝ) (μ : ℝ) (h : List (O × A)) :
    centeredReturn r μ h = discountedReturn (fun t ↦ r t - μ) (fun _ ↦ 1) h := by
  unfold centeredReturn; rfl

/-- Centered cumulative return on the empty history is `0`. -/
@[simp]
theorem centeredReturn_nil (r : O × A → ℝ) (μ : ℝ) : centeredReturn r μ [] = 0 := by
  simp [centeredReturn_def]

/-- Recursive unfolding of `centeredReturn` on a cons history. -/
@[simp]
theorem centeredReturn_cons (r : O × A → ℝ) (μ : ℝ) (t : O × A) (h : List (O × A)) :
    centeredReturn r μ (t :: h) = r t - μ + centeredReturn r μ h := by
  simp [centeredReturn_def]

/-- Along any finite history `h`, the centered return equals the undiscounted return minus
`|h| * μ`. -/
theorem centeredReturn_eq_discountedReturn_sub_length (r : O × A → ℝ) (μ : ℝ)
    (h : List (O × A)) :
    centeredReturn r μ h = discountedReturn r (fun _ ↦ 1) h - (h.length : ℝ) * μ := by
  induction h with
  | nil => simp
  | cons t hs ih =>
    rw [centeredReturn_cons, ih, discountedReturn_cons, one_mul, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    ring

/-- Expectation decomposition for the bias value (lines 1011–1014 of `icml_paper.tex`): the
expected centered return over the `n`-step induced history distribution equals `V^π_n - n * μ`. -/
theorem expect_centeredReturn_inducedHistDist (e : Environment O A) (π : Policy O A)
    (r : O × A → ℝ) (μ : ℝ) (n : ℕ) :
    FinDist.expect (centeredReturn r μ) (inducedHistDist e π n) =
      nStepValue e π r (fun _ ↦ 1) n - (n : ℝ) * μ := by
  have hcongr :
      FinDist.expect (centeredReturn r μ) (inducedHistDist e π n) =
        FinDist.expect (fun h ↦ discountedReturn r (fun _ ↦ 1) h - (n : ℝ) * μ)
          (inducedHistDist e π n) := by
    rw [FinDist.expect_eq_sum_support, FinDist.expect_eq_sum_support]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rw [centeredReturn_eq_discountedReturn_sub_length,
      length_eq_of_mem_support_inducedHistDist hh]
  rw [hcongr, FinDist.expect_sub, FinDist.expect_const, ← nStepValue_def]

/-- Definition 2 (Bias Value, lines 997–1002 of `icml_paper.tex`): policy `π` in environment `e`
with reward `r` and average reward `μ` has bias value `V` if the expected centered `n`-step return
converges to `V` as `n → ∞`. -/
def HasBiasValue (e : Environment O A) (π : Policy O A) (r : O × A → ℝ) (μ V : ℝ) : Prop :=
  Filter.Tendsto
    (fun n : ℕ ↦ FinDist.expect (centeredReturn r μ) (inducedHistDist e π n))
    Filter.atTop (nhds V)

/-- Definitional unfolding of `HasBiasValue`. -/
theorem hasBiasValue_def (e : Environment O A) (π : Policy O A) (r : O × A → ℝ) (μ V : ℝ) :
    HasBiasValue e π r μ V =
      Filter.Tendsto
        (fun n : ℕ ↦ FinDist.expect (centeredReturn r μ) (inducedHistDist e π n))
        Filter.atTop (nhds V) := by
  unfold HasBiasValue; rfl

/-- Characterization of `HasBiasValue`. -/
@[simp, grind =]
theorem hasBiasValue_iff (e : Environment O A) (π : Policy O A) (r : O × A → ℝ) (μ V : ℝ) :
    HasBiasValue e π r μ V ↔
      Filter.Tendsto
        (fun n : ℕ ↦ FinDist.expect (centeredReturn r μ) (inducedHistDist e π n))
        Filter.atTop (nhds V) :=
  Iff.rfl

/-- Reformulation of `HasBiasValue` via the decomposition `V^π_n - n * μ → V` (lines 1012–1014 of
`icml_paper.tex`). -/
theorem hasBiasValue_iff_tendsto_sub (e : Environment O A) (π : Policy O A) (r : O × A → ℝ)
    (μ V : ℝ) :
    HasBiasValue e π r μ V ↔
      Filter.Tendsto (fun n : ℕ ↦ nStepValue e π r (fun _ ↦ 1) n - (n : ℝ) * μ)
        Filter.atTop (nhds V) := by
  simp only [hasBiasValue_iff, expect_centeredReturn_inducedHistDist]

/-- The bias value of a policy relative to `μ`, when it exists, is unique. -/
theorem HasBiasValue.unique {e : Environment O A} {π : Policy O A} {r : O × A → ℝ}
    {μ V₁ V₂ : ℝ} (h₁ : HasBiasValue e π r μ V₁) (h₂ : HasBiasValue e π r μ V₂) :
    V₁ = V₂ :=
  tendsto_nhds_unique ((hasBiasValue_iff e π r μ V₁).mp h₁)
    ((hasBiasValue_iff e π r μ V₂).mp h₂)

/-- Existence of a finite bias value `V` relative to `μ` implies that `μ` is the average reward
of policy `π` (since `V^π_n / n = μ + (V^π_n - n * μ) / n → μ`). -/
theorem HasBiasValue.hasAverageReward {e : Environment O A} {π : Policy O A} {r : O × A → ℝ}
    {μ V : ℝ} (h : HasBiasValue e π r μ V) :
    HasAverageReward e π r μ := by
  have ht := (hasBiasValue_iff_tendsto_sub e π r μ V).mp h
  rw [hasAverageReward_iff, tendsto_order]
  constructor
  · intro a ha
    have hδ : 0 < μ - a := sub_pos.mpr ha
    have hlow : ∀ᶠ n : ℕ in Filter.atTop, V - 1 < nStepValue e π r (fun _ ↦ 1) n - (n : ℝ) * μ :=
      (tendsto_order.mp ht).1 (V - 1) (by linarith)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hlow
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((|V - 1| + 1) / (μ - a))
    rw [Filter.eventually_atTop]
    refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
    have hn₁ : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ 1)) hn
    have hn₂ : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ 1)) hn
    have hn_one : 1 ≤ n := le_trans (le_max_right (max N₁ N₂) 1) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN₂_le : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn₂
    have hmul : |V - 1| + 1 < (n : ℝ) * (μ - a) :=
      (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hN₂ hN₂_le)
    have hbound : -(V - 1) ≤ |V - 1| := neg_le_abs (V - 1)
    have hstep := hN₁ n hn₁
    rw [lt_div_iff₀ hn_pos]
    linarith
  · intro b hb
    have hδ : 0 < b - μ := sub_pos.mpr hb
    have hhigh : ∀ᶠ n : ℕ in Filter.atTop, nStepValue e π r (fun _ ↦ 1) n - (n : ℝ) * μ < V + 1 :=
      (tendsto_order.mp ht).2 (V + 1) (by linarith)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hhigh
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((|V + 1| + 1) / (b - μ))
    rw [Filter.eventually_atTop]
    refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
    have hn₁ : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ 1)) hn
    have hn₂ : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ 1)) hn
    have hn_one : 1 ≤ n := le_trans (le_max_right (max N₁ N₂) 1) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN₂_le : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn₂
    have hmul : |V + 1| + 1 < (n : ℝ) * (b - μ) :=
      (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hN₂ hN₂_le)
    have hbound : V + 1 ≤ |V + 1| := le_abs_self (V + 1)
    have hstep := hN₁ n hn₁
    rw [div_lt_iff₀ hn_pos]
    linarith

/-- Sequence-level core of Proposition 10.2 (`\biasoptimal`): if `V_A n - n * μ → B_A` and
`V_B n - n * μ → B_B` with `B_B < B_A`, then eventually `V_B n < V_A n`. -/
theorem eventually_lt_of_tendsto_sub_lt {V_A V_B : ℕ → ℝ} {μ B_A B_B : ℝ}
    (hA : Filter.Tendsto (fun n : ℕ ↦ V_A n - (n : ℝ) * μ) Filter.atTop (nhds B_A))
    (hB : Filter.Tendsto (fun n : ℕ ↦ V_B n - (n : ℝ) * μ) Filter.atTop (nhds B_B))
    (hB_lt : B_B < B_A) :
    ∃ N : ℕ, ∀ n ≥ N, V_B n < V_A n := by
  have hmidA : (B_A + B_B) / 2 < B_A := by linarith
  have hmidB : B_B < (B_A + B_B) / 2 := by linarith
  have hA_ev : ∀ᶠ n : ℕ in Filter.atTop, (B_A + B_B) / 2 < V_A n - (n : ℝ) * μ :=
    (tendsto_order.mp hA).1 ((B_A + B_B) / 2) hmidA
  have hB_ev : ∀ᶠ n : ℕ in Filter.atTop, V_B n - (n : ℝ) * μ < (B_A + B_B) / 2 :=
    (tendsto_order.mp hB).2 ((B_A + B_B) / 2) hmidB
  obtain ⟨N_A, hN_A⟩ := Filter.eventually_atTop.mp hA_ev
  obtain ⟨N_B, hN_B⟩ := Filter.eventually_atTop.mp hB_ev
  refine ⟨max N_A N_B, fun n hn ↦ ?_⟩
  have h1 := hN_A n (le_trans (le_max_left N_A N_B) hn)
  have h2 := hN_B n (le_trans (le_max_right N_A N_B) hn)
  linarith

/-- Proposition 10.2 (`\biasoptimal`, lines 1003–1038 of `icml_paper.tex`): for any two policies
`π_A, π_B` with equal average rewards `μ_A = μ_B` whose bias values `V_A, V_B` exist with
`V_B < V_A`, there exists a horizon `N` such that for all `n ≥ N`, the undiscounted `n`-step value
of `π_A` strictly exceeds that of `π_B`. -/
theorem exists_nStepValue_lt_of_hasBiasValue_lt {e : Environment O A} {r : O × A → ℝ}
    {π_A π_B : Policy O A} {μ_A μ_B V_A V_B : ℝ} (hμ : μ_A = μ_B)
    (hVA : HasBiasValue e π_A r μ_A V_A) (hVB : HasBiasValue e π_B r μ_B V_B)
    (hV : V_B < V_A) :
    ∃ N : ℕ, ∀ n ≥ N,
      nStepValue e π_B r (fun _ ↦ 1) n < nStepValue e π_A r (fun _ ↦ 1) n := by
  subst hμ
  exact eventually_lt_of_tendsto_sub_lt
    ((hasBiasValue_iff_tendsto_sub e π_A r μ_A V_A).mp hVA)
    ((hasBiasValue_iff_tendsto_sub e π_B r μ_A V_B).mp hVB)
    hV

/-- Under the hypotheses of Proposition 10.2 (`μ_A = μ_B` and `V_B < V_A`), `π_A` is weakly
preferred to `π_B` under undiscounted reward preference `PolicyPrefReward`. -/
theorem policyPrefReward_of_hasBiasValue_lt {e : Environment O A} {r : O × A → ℝ}
    {π_A π_B : Policy O A} {μ_A μ_B V_A V_B : ℝ} (hμ : μ_A = μ_B)
    (hVA : HasBiasValue e π_A r μ_A V_A) (hVB : HasBiasValue e π_B r μ_B V_B)
    (hV : V_B < V_A) :
    PolicyPrefReward e r (fun _ ↦ 1) π_A π_B := by
  rw [policyPrefReward_iff]
  obtain ⟨N, hN⟩ := exists_nStepValue_lt_of_hasBiasValue_lt hμ hVA hVB hV
  exact ⟨N, fun n hn ↦ (hN n hn).le⟩

/-- Under the hypotheses of Proposition 10.2 (`μ_A = μ_B` and `V_B < V_A`), `π_B` is not weakly
preferred to `π_A` under undiscounted reward preference `PolicyPrefReward`. -/
theorem not_policyPrefReward_of_hasBiasValue_lt {e : Environment O A} {r : O × A → ℝ}
    {π_A π_B : Policy O A} {μ_A μ_B V_A V_B : ℝ} (hμ : μ_A = μ_B)
    (hVA : HasBiasValue e π_A r μ_A V_A) (hVB : HasBiasValue e π_B r μ_B V_B)
    (hV : V_B < V_A) :
    ¬ PolicyPrefReward e r (fun _ ↦ 1) π_B π_A := by
  rw [policyPrefReward_iff]
  rintro ⟨N₁, hN₁⟩
  obtain ⟨N₂, hN₂⟩ := exists_nStepValue_lt_of_hasBiasValue_lt hμ hVA hVB hV
  have hle := hN₁ (max N₁ N₂) (le_max_left N₁ N₂)
  have hlt := hN₂ (max N₁ N₂) (le_max_right N₁ N₂)
  linarith

/-- One-step additive recursion for the undiscounted `n`-step value `V^π_{n+1}`: it equals `V^π_n`
plus the expected step reward at step `n + 1`. -/
theorem nStepValue_succ_of_const_one (e : Environment O A) (π : Policy O A) (r : O × A → ℝ)
    (n : ℕ) :
    nStepValue e π r (fun _ ↦ 1) (n + 1) =
      nStepValue e π r (fun _ ↦ 1) n +
        FinDist.expect
          (fun h ↦ FinDist.expect (fun o ↦ FinDist.expect (fun a ↦ r (o, a)) (π h o)) (e h))
          (inducedHistDist e π n) := by
  rw [nStepValue_def, inducedHistDist_succ, FinDist.expect_bind]
  have hstep :
      (fun h ↦
        FinDist.expect (discountedReturn r (fun _ ↦ 1))
          (FinDist.bind (e h) fun o ↦ FinDist.map (fun a ↦ h ++ [(o, a)]) (π h o))) =
      fun h ↦
        discountedReturn r (fun _ ↦ 1) h +
          FinDist.expect (fun o ↦ FinDist.expect (fun a ↦ r (o, a)) (π h o)) (e h) := by
    funext h
    rw [FinDist.expect_bind]
    have hinner :
        (fun o ↦
          FinDist.expect (discountedReturn r (fun _ ↦ 1))
            (FinDist.map (fun a ↦ h ++ [(o, a)]) (π h o))) =
        fun o ↦
          discountedReturn r (fun _ ↦ 1) h + FinDist.expect (fun a ↦ r (o, a)) (π h o) := by
      funext o
      rw [FinDist.expect_map]
      have hcomp :
          discountedReturn r (fun _ ↦ 1) ∘ (fun a ↦ h ++ [(o, a)]) =
            fun a ↦ discountedReturn r (fun _ ↦ 1) h + r (o, a) := by
        funext a
        simp [discountedReturn_append_of_const_one]
      rw [hcomp, FinDist.expect_add, FinDist.expect_const]
    rw [hinner, FinDist.expect_add, FinDist.expect_const]
  rw [hstep, FinDist.expect_add, ← nStepValue_def]

/-- If the expected single-step reward of policy `π` in environment `e` equals `μ` at every
history, then `nStepValue e π r (fun _ ↦ 1) n = n * μ` for all `n`. -/
theorem nStepValue_eq_mul_of_step_expect_eq {e : Environment O A} {π : Policy O A}
    {r : O × A → ℝ} {μ : ℝ}
    (hstep : ∀ h,
      FinDist.expect (fun o ↦ FinDist.expect (fun a ↦ r (o, a)) (π h o)) (e h) = μ)
    (n : ℕ) :
    nStepValue e π r (fun _ ↦ 1) n = (n : ℝ) * μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [nStepValue_succ_of_const_one, ih]
    simp_rw [hstep, FinDist.expect_const, Nat.cast_add, Nat.cast_one]
    ring

/-- If the expected single-step reward of policy `π` in environment `e` equals `μ` at every
history, then `π` has average reward `μ` and bias value `0`. -/
theorem hasAverageReward_and_hasBiasValue_zero_of_step_expect_eq
    {e : Environment O A} {π : Policy O A} {r : O × A → ℝ} {μ : ℝ}
    (hstep : ∀ h,
      FinDist.expect (fun o ↦ FinDist.expect (fun a ↦ r (o, a)) (π h o)) (e h) = μ) :
    HasAverageReward e π r μ ∧ HasBiasValue e π r μ 0 := by
  have hbias : HasBiasValue e π r μ 0 := by
    rw [hasBiasValue_iff_tendsto_sub]
    have hconst : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
    refine hconst.congr fun n ↦ ?_
    rw [nStepValue_eq_mul_of_step_expect_eq hstep n, sub_self]
  exact ⟨hbias.hasAverageReward, hbias⟩

/-- Non-vacuity witness for Section 10: on a concrete two-action environment, there exist policies
`π₁, π₀, π_tr` such that `π₁` and `π₀` have distinct average rewards (`1 > 0`), while `π₁` and
`π_tr` share the same average reward (`1`) with distinct bias values (`0 > -1`). -/
theorem exists_policies_with_distinct_averageReward_and_biasValue :
    ∃ (e : Environment Unit Bool) (r : Unit × Bool → ℝ) (π₁ π₀ π_tr : Policy Unit Bool),
      HasAverageReward e π₁ r 1 ∧ HasAverageReward e π₀ r 0 ∧
      HasAverageReward e π_tr r 1 ∧
      HasBiasValue e π₁ r 1 0 ∧ HasBiasValue e π_tr r 1 (-1) := by
  let e : Environment Unit Bool := fun _ ↦ FinDist.dirac ()
  let r : Unit × Bool → ℝ := fun oa ↦ if oa.2 then 1 else 0
  let π₁ : Policy Unit Bool := fun _ _ ↦ FinDist.dirac true
  let π₀ : Policy Unit Bool := fun _ _ ↦ FinDist.dirac false
  let π_tr : Policy Unit Bool := fun h _ ↦
    if h.isEmpty then FinDist.dirac false else FinDist.dirac true
  have h₁ : HasAverageReward e π₁ r 1 ∧ HasBiasValue e π₁ r 1 0 :=
    hasAverageReward_and_hasBiasValue_zero_of_step_expect_eq fun h ↦ by
      simp [e, π₁, r]
  have h₀ : HasAverageReward e π₀ r 0 ∧ HasBiasValue e π₀ r 0 0 :=
    hasAverageReward_and_hasBiasValue_zero_of_step_expect_eq fun h ↦ by
      simp [e, π₀, r]
  have htr_val : ∀ n : ℕ, 1 ≤ n → nStepValue e π_tr r (fun _ ↦ 1) n = (n : ℝ) - 1 := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk
        rw [nStepValue_succ_of_const_one, nStepValue_zero]
        simp [e, π_tr, r]
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        rw [nStepValue_succ_of_const_one, ih hk1]
        have hexp :
            FinDist.expect
              (fun h ↦
                FinDist.expect (fun o ↦ FinDist.expect (fun a ↦ r (o, a)) (π_tr h o)) (e h))
              (inducedHistDist e π_tr k) = 1 := by
          have hcongr :
              FinDist.expect
                (fun h ↦
                  FinDist.expect (fun o ↦ FinDist.expect (fun a ↦ r (o, a)) (π_tr h o)) (e h))
                (inducedHistDist e π_tr k) =
              FinDist.expect (fun _ ↦ (1 : ℝ)) (inducedHistDist e π_tr k) := by
            rw [FinDist.expect_eq_sum_support, FinDist.expect_eq_sum_support]
            refine Finset.sum_congr rfl fun h hh ↦ ?_
            have hlen := length_eq_of_mem_support_inducedHistDist hh
            have hne : h ≠ [] := by
              rintro rfl
              exact hk hlen.symm
            simp [e, π_tr, r, hne]
          rw [hcongr, FinDist.expect_const]
        rw [hexp, Nat.cast_add, Nat.cast_one]
        ring
  have htr_bias : HasBiasValue e π_tr r 1 (-1) := by
    rw [hasBiasValue_iff_tendsto_sub]
    have hconst : Filter.Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) Filter.atTop (nhds (-1)) :=
      tendsto_const_nhds
    refine hconst.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    rw [htr_val n hn]
    ring
  exact ⟨e, r, π₁, π₀, π_tr, h₁.1, h₀.1, htr_bias.hasAverageReward, h₁.2, htr_bias⟩

end AverageReward

end Papers.arxiv_2212_10420

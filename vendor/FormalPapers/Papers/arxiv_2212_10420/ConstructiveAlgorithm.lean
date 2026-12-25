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

public import Papers.arxiv_2212_10420.Foundations

import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constructive Preference Sorting, Scaling, and Reward-Discount Design

Formalization of Section 11 (*A Constructive Algorithm*) and Algorithms 1–3
(`algorithms/alg_prefs_to_reward.tex`, `algorithms/prefsort.tex`, `algorithms/prefscale.tex`) of
Bowling, Martin, Abel, and Dabney, *Settling the Reward Hypothesis* (`arXiv:2212.10420v2`,
`icml_paper.tex`).

## Main declarations

- **Algorithm 2 (`PrefSort`)**: `prefSort` (via `List.mergeSort`), `prefSort_def`, `prefSort_perm`,
  `mem_prefSort_iff`, `length_prefSort`, `prefSort_pairwise`, `prefSortLiteralPartition`,
  `prefSortLiteralPartitionZeroBased`, `prefSort_literal_two_elem_self_loop`, and
  `prefSort_literal_zero_based_two_elem_self_loop`.
- **Algorithm 3 (`PrefScale`)**: `prefScaleLiteralStep`, `prefScale_literal_first_step_gt_one`,
  `strictPref_mix_left_of_lt_one`, `strictPref_mix_of_lt`, `prefScaleBisectStep`,
  `prefScaleBisectInterval`, `prefScaleBisect`, `prefScaleBisectStep_invariant`,
  `prefScaleBisectInterval_bounds`, `abs_prefScaleBisect_sub_le`, `abs_prefScaleBisect_sub_lt`.
- **Algorithm 1 (`Reward and Discount Design`)**: `algUtility`, `algReward`, `algDiscount`,
  `algDiscountWithRef`, `algUtility_eq_scaled_utility`, `algReward_eq_scaled_reward`,
  `algDiscount_eq_discount_of_ne_zero`, `algDiscount_div_zero_of_reward_eq_zero`,
  `algDiscount_recovered_via_reference_outcome`, `abs_algUtility_prefScaleBisect_sub_lt`,
  `abs_algReward_prefScaleBisect_sub_lt`, and `nonvacuity_constructive_algorithm_witness`.

## Source correspondence

Corresponds to `icml_paper.tex` (`arXiv:2212.10420v2`, Section 11,
lines 1039–1075) and `algorithms/{alg_prefs_to_reward,prefsort,prefscale}.tex`.

## Formalization Notes

- **Algorithm 2 (`PrefSort`, `algorithms/prefsort.tex` lines 17–26)**: Although Section 11
  (lines 1050 and 1061) specifies MergeSort in $O(n \log n)$ operations, `algorithms/prefsort.tex`
  partitions around `t_{⌊n/2⌋}` without removing the pivot, placing all `t_i ≿ pivot` into `K`
  and recursing on `PrefSort(K)`. On `[t₁, t₂]` with `t₂ ≿ t₁` (1-based) or `t₁ ~ t₂` (0-based),
  `K = [t₁, t₂]` does not decrease list length (`prefSort_literal_two_elem_self_loop`,
  `prefSort_literal_zero_based_two_elem_self_loop`).
- **Algorithm 3 (`PrefScale`, `algorithms/prefscale.tex` lines 15–19)**: Initializing at `p⁰ = 1`
  yields `p¹ = 3/2 > 1` whenever `t_i ≻ t_min` (`prefScale_literal_first_step_gt_one`). Repaired
  via interval bisection `prefScaleBisect`.
- **Algorithm 1 (`Reward and Discount Design`, `algorithms/alg_prefs_to_reward.tex` line 26)**:
  When `r(t) = 0`, both `u_alg([t]) = 0` and `u_alg([t, t]) = 0`
  (`algDiscount_div_zero_of_reward_eq_zero`), repaired by `algDiscountWithRef`
  (`algDiscount_recovered_via_reference_outcome`).
-/

public section

namespace Papers.arxiv_2212_10420

open Order GameTheory

section ConstructiveAlgorithm

variable {α T : Type*}

/-! ### Algorithm 2: `PrefSort` -/

/-- Algorithm 2 (`PrefSort`,  in `algorithms/prefsort.tex` and Section 11,
line 1050): sorts `xs` in ascending preference order `t₁ ≾ t₂ ≾ ⋯ ≾ t_n` via `List.mergeSort`. -/
def prefSort (pref : FinDist α → FinDist α → Prop) [DecidableRel pref]
    (xs : List (FinDist α)) : List (FinDist α) :=
  xs.mergeSort (fun A B ↦ decide (pref B A))

/-- Definitional unfolding of `prefSort`. -/
theorem prefSort_def (pref : FinDist α → FinDist α → Prop) [DecidableRel pref]
    (xs : List (FinDist α)) :
    prefSort pref xs = xs.mergeSort (fun A B ↦ decide (pref B A)) := by unfold prefSort; rfl

/-- `prefSort pref xs` is a permutation of `xs`. -/
theorem prefSort_perm (pref : FinDist α → FinDist α → Prop) [DecidableRel pref]
    (xs : List (FinDist α)) : (prefSort pref xs).Perm xs := by
  rw [prefSort_def]; exact List.mergeSort_perm xs (fun A B ↦ decide (pref B A))

/-- Membership in `prefSort pref xs` agrees with membership in `xs`. -/
@[simp]
theorem mem_prefSort_iff (pref : FinDist α → FinDist α → Prop) [DecidableRel pref]
    {xs : List (FinDist α)} {A : FinDist α} : A ∈ prefSort pref xs ↔ A ∈ xs :=
  (prefSort_perm pref xs).mem_iff

/-- The length of `prefSort pref xs` equals the length of `xs`. -/
@[simp]
theorem length_prefSort (pref : FinDist α → FinDist α → Prop) [DecidableRel pref]
    (xs : List (FinDist α)) : (prefSort pref xs).length = xs.length :=
  (prefSort_perm pref xs).length_eq

/-- Under completeness and transitivity (Axioms 1 and 2), `prefSort pref xs` is pairwise sorted in
ascending preference order `t₁ ≾ t₂ ≾ ⋯ ≾ t_n`. -/
theorem prefSort_pairwise {pref : FinDist α → FinDist α → Prop} [DecidableRel pref]
    (hc : IsCompletePref pref) (ht : IsTransitivePref pref) (xs : List (FinDist α)) :
    (prefSort pref xs).Pairwise (fun A B ↦ pref B A) := by
  rw [prefSort_def]
  have htrans : ∀ A B C : FinDist α,
      decide (pref B A) = true → decide (pref C B) = true → decide (pref C A) = true := by
    intro A B C hAB hBC; rw [decide_eq_true_iff] at hAB hBC ⊢
    exact (isTransitivePref_iff pref).mp ht C B A hBC hAB
  have htotal : ∀ A B : FinDist α, (decide (pref B A) || decide (pref A B)) = true := by
    intro A B; rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
    exact (isCompletePref_iff pref).mp hc B A
  exact (List.pairwise_mergeSort htrans htotal xs).imp fun h ↦ of_decide_eq_true h

/-- Literal partition step in `algorithms/prefsort.tex` (lines 17–24) using 1-based pivot index
`⌊n / 2⌋` (0-based index `xs.length / 2 - 1`): partitions `xs` into `(L, K)` where `K` retains
elements `t_i ≿ pivot` (including the pivot) and `L` retains the rest. -/
def prefSortLiteralPartition (pref : FinDist α → FinDist α → Prop) [DecidableRel pref]
    (xs : List (FinDist α)) : List (FinDist α) × List (FinDist α) :=
  match xs[xs.length / 2 - 1]? with
  | none => ([], [])
  | some pivot =>
    (xs.filter (fun t ↦ decide (¬ pref t pivot)), xs.filter (fun t ↦ decide (pref t pivot)))

/-- Definitional unfolding of `prefSortLiteralPartition`. -/
theorem prefSortLiteralPartition_def (pref : FinDist α → FinDist α → Prop) [DecidableRel pref]
    (xs : List (FinDist α)) :
    prefSortLiteralPartition pref xs =
      match xs[xs.length / 2 - 1]? with
      | none => ([], [])
      | some pivot =>
        (xs.filter (fun t ↦ decide (¬ pref t pivot)),
          xs.filter (fun t ↦ decide (pref t pivot))) := by unfold prefSortLiteralPartition; rfl

/-- Non-termination bug in literal `PrefSort` (`algorithms/prefsort.tex` lines 17–26): for any
complete `pref` and `t₁, t₂` with `pref t₂ t₁`, the 1-based partition of `[t₁, t₂]` around
`t_{⌊2/2⌋} = t₁` yields `([], [t₁, t₂])`, so `PrefSort(K)` does not decrease length. -/
theorem prefSort_literal_two_elem_self_loop
    {pref : FinDist α → FinDist α → Prop} [DecidableRel pref]
    (hc : IsCompletePref pref) (t₁ t₂ : FinDist α) (h21 : pref t₂ t₁) :
    prefSortLiteralPartition pref [t₁, t₂] = ([], [t₁, t₂]) ∧
      (prefSortLiteralPartition pref [t₁, t₂]).2.length =
        ([t₁, t₂] : List (FinDist α)).length := by
  have h11 : pref t₁ t₁ := hc.refl t₁
  have hpart : prefSortLiteralPartition pref [t₁, t₂] = ([], [t₁, t₂]) := by
    rw [prefSortLiteralPartition_def]; simp [h11, h21]
  exact ⟨hpart, by rw [hpart]⟩

/-- Zero-based pivot variant (`xs[xs.length / 2]?`) of the literal `PrefSort` partition in
`algorithms/prefsort.tex` (lines 17–24). -/
def prefSortLiteralPartitionZeroBased (pref : FinDist α → FinDist α → Prop) [DecidableRel pref]
    (xs : List (FinDist α)) : List (FinDist α) × List (FinDist α) :=
  match xs[xs.length / 2]? with
  | none => ([], [])
  | some pivot =>
    (xs.filter (fun t ↦ decide (¬ pref t pivot)), xs.filter (fun t ↦ decide (pref t pivot)))

/-- Definitional unfolding of `prefSortLiteralPartitionZeroBased`. -/
theorem prefSortLiteralPartitionZeroBased_def
    (pref : FinDist α → FinDist α → Prop) [DecidableRel pref] (xs : List (FinDist α)) :
    prefSortLiteralPartitionZeroBased pref xs =
      match xs[xs.length / 2]? with
      | none => ([], [])
      | some pivot =>
        (xs.filter (fun t ↦ decide (¬ pref t pivot)),
          xs.filter (fun t ↦ decide (pref t pivot))) := by
  unfold prefSortLiteralPartitionZeroBased; rfl

/-- Under 0-based indexing (`xs[xs.length / 2]?`), the literal `PrefSort` partition also loops on
two indifferent elements `Indiff pref t₁ t₂` under complete `pref`, yielding `([], [t₁, t₂])`. -/
theorem prefSort_literal_zero_based_two_elem_self_loop
    {pref : FinDist α → FinDist α → Prop} [DecidableRel pref]
    (hc : IsCompletePref pref) (t₁ t₂ : FinDist α) (hind : Indiff pref t₁ t₂) :
    prefSortLiteralPartitionZeroBased pref [t₁, t₂] = ([], [t₁, t₂]) ∧
      (prefSortLiteralPartitionZeroBased pref [t₁, t₂]).2.length =
        ([t₁, t₂] : List (FinDist α)).length := by
  rw [indiff_iff] at hind
  have h12 : pref t₁ t₂ := hind.1
  have h22 : pref t₂ t₂ := hc.refl t₂
  have hpart : prefSortLiteralPartitionZeroBased pref [t₁, t₂] = ([], [t₁, t₂]) := by
    rw [prefSortLiteralPartitionZeroBased_def]; simp [h12, h22]
  exact ⟨hpart, by rw [hpart]⟩

/-! ### Algorithm 3: `PrefScale` and Repaired Interval Bisection -/

/-- One step of the literal update rule in Algorithm 3 (`PrefScale`, ,
`algorithms/prefscale.tex` lines 18–24) at mixture weight `p ∈ [0, 1]`. -/
noncomputable def prefScaleLiteralStep (pref : FinDist α → FinDist α → Prop)
    [DecidableRel (StrictPref pref)] (t_min t_max t_i : FinDist α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  let M := FinDist.mix p hp0 hp1 t_min t_max
  if StrictPref pref t_i M then 3 * p / 2 else if StrictPref pref M t_i then p / 2 else p

/-- Definitional unfolding of `prefScaleLiteralStep`. -/
theorem prefScaleLiteralStep_def (pref : FinDist α → FinDist α → Prop)
    [DecidableRel (StrictPref pref)] (t_min t_max t_i : FinDist α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prefScaleLiteralStep pref t_min t_max t_i p hp0 hp1 =
      (let M := FinDist.mix p hp0 hp1 t_min t_max
      if StrictPref pref t_i M then 3 * p / 2 else if StrictPref pref M t_i then p / 2 else p) := by
  unfold prefScaleLiteralStep; rfl

/-- Compiled source discrepancy in Algorithm 3 (`algorithms/prefscale.tex` lines 15–19):
initializing at `p⁰_i = 1` tests `t_min`, so for any `t_i ≻ t_min` the first update sets
`p¹_i = 3 / 2 > 1`, leaving `[0, 1]`. -/
theorem prefScale_literal_first_step_gt_one {pref : FinDist α → FinDist α → Prop}
    [DecidableRel (StrictPref pref)] {t_min t_max t_i : FinDist α}
    (hti : StrictPref pref t_i t_min) :
    prefScaleLiteralStep pref t_min t_max t_i 1 zero_le_one le_rfl = 3 / 2 ∧
      (1 : ℝ) < prefScaleLiteralStep pref t_min t_max t_i 1 zero_le_one le_rfl := by
  have hstep : prefScaleLiteralStep pref t_min t_max t_i 1 zero_le_one le_rfl = 3 / 2 := by
    rw [prefScaleLiteralStep_def]; simp only [FinDist.mix_one, hti, ↓reduceIte]; ring
  exact ⟨hstep, by rw [hstep]; norm_num⟩

/-- Strict monotonicity of mixtures between `t_min` and `t_max` with respect to the weight on
`t_min`: under `IsIndependentPref pref`, `t_max ≻ t_min`, and `0 ≤ p < 1`,
`FinDist.mix p hp0 hp1.le t_min t_max ≻ t_min`. -/
theorem strictPref_mix_left_of_lt_one {pref : FinDist α → FinDist α → Prop}
    (hind : IsIndependentPref pref) {t_min t_max : FinDist α}
    (hstrict : StrictPref pref t_max t_min) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    StrictPref pref (FinDist.mix p hp0 hp1.le t_min t_max) t_min := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simpa using hstrict
  · have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
    have h1p_lt : 1 - p < 1 := by linarith
    have hind1 := ((isIndependentPref_iff).mp hind) t_max t_min t_min (1 - p) h1p_pos h1p_lt
    have hind2 := ((isIndependentPref_iff).mp hind) t_min t_max t_min (1 - p) h1p_pos h1p_lt
    change pref t_max t_min ↔ pref (FinDist.mix (1 - p) h1p_pos.le h1p_lt.le t_max t_min)
      (FinDist.mix (1 - p) h1p_pos.le h1p_lt.le t_min t_min) at hind1
    change pref t_min t_max ↔ pref (FinDist.mix (1 - p) h1p_pos.le h1p_lt.le t_min t_min)
      (FinDist.mix (1 - p) h1p_pos.le h1p_lt.le t_max t_min) at hind2
    have hcomm : FinDist.mix (1 - p) h1p_pos.le h1p_lt.le t_max t_min =
        FinDist.mix p hp0 hp1.le t_min t_max := by ext x; simp only [FinDist.mix_weights]; ring
    rw [hcomm, FinDist.mix_self] at hind1 hind2
    rw [strictPref_iff] at hstrict ⊢
    exact ⟨hind1.mp hstrict.1, fun h ↦ hstrict.2 (hind2.mpr h)⟩

/-- Strict monotonicity of mixtures between `t_min` and `t_max`: under `IsIndependentPref pref` and
`t_max ≻ t_min`, a smaller weight `p < q` on `t_min` yields a strictly preferred mixture. -/
theorem strictPref_mix_of_lt {pref : FinDist α → FinDist α → Prop}
    (hind : IsIndependentPref pref) {t_min t_max : FinDist α}
    (hstrict : StrictPref pref t_max t_min) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p < q) :
    StrictPref pref (FinDist.mix p hp0 hp1 t_min t_max) (FinDist.mix q hq0 hq1 t_min t_max) := by
  have hp_lt_one : p < 1 := lt_of_lt_of_le hpq hq1
  have hMp_min := strictPref_mix_left_of_lt_one hind hstrict hp0 hp_lt_one
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt_one
  · simpa using hMp_min
  · have hden_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
    let r := (q - p) / (1 - p)
    have hr0 : 0 < r := div_pos (sub_pos.mpr hpq) hden_pos
    have hr1 : r < 1 := (div_lt_one hden_pos).mpr (by linarith)
    set Mp := FinDist.mix p hp0 hp1 t_min t_max
    have hind1 := ((isIndependentPref_iff).mp hind) Mp t_min Mp r hr0 hr1
    have hind2 := ((isIndependentPref_iff).mp hind) t_min Mp Mp r hr0 hr1
    change pref Mp t_min ↔
      pref (FinDist.mix r hr0.le hr1.le Mp Mp) (FinDist.mix r hr0.le hr1.le t_min Mp) at hind1
    change pref t_min Mp ↔
      pref (FinDist.mix r hr0.le hr1.le t_min Mp) (FinDist.mix r hr0.le hr1.le Mp Mp) at hind2
    have hMq : FinDist.mix r hr0.le hr1.le t_min Mp = FinDist.mix q hq0 hq1 t_min t_max := by
      ext x; simp only [Mp, FinDist.mix_weights, r]
      have hden_ne : 1 - p ≠ 0 := hden_pos.ne'
      field_simp; ring
    rw [FinDist.mix_self, hMq] at hind1 hind2
    rw [strictPref_iff] at hMp_min ⊢
    exact ⟨hind1.mp hMp_min.1, fun h ↦ hMp_min.2 (hind2.mpr h)⟩

/-- Repaired binary-search interval step for `PrefScale`: given
`iv = (low, high) ⊆ [0, 1]`, tests the midpoint `m = (low + high) / 2` and narrows to `(low, m)`,
`(m, high)`, or `(m, m)`. -/
noncomputable def prefScaleBisectStep (pref : FinDist α → FinDist α → Prop)
    [DecidableRel (StrictPref pref)] (t_min t_max t_i : FinDist α) (iv : ℝ × ℝ) : ℝ × ℝ :=
  let m := (iv.1 + iv.2) / 2
  if hm : 0 ≤ m ∧ m ≤ 1 then
    let M := FinDist.mix m hm.1 hm.2 t_min t_max
    if StrictPref pref t_i M then (iv.1, m)
    else if StrictPref pref M t_i then (m, iv.2)
    else (m, m)
  else iv

/-- Definitional unfolding of `prefScaleBisectStep`. -/
theorem prefScaleBisectStep_def (pref : FinDist α → FinDist α → Prop)
    [DecidableRel (StrictPref pref)] (t_min t_max t_i : FinDist α) (iv : ℝ × ℝ) :
    prefScaleBisectStep pref t_min t_max t_i iv =
      (let m := (iv.1 + iv.2) / 2
      if hm : 0 ≤ m ∧ m ≤ 1 then
        let M := FinDist.mix m hm.1 hm.2 t_min t_max
        if StrictPref pref t_i M then (iv.1, m)
        else if StrictPref pref M t_i then (m, iv.2)
        else (m, m)
      else iv) := by unfold prefScaleBisectStep; rfl

/-- The `k`-th search interval `[low_k, high_k]` of repaired `PrefScale` starting from `[0, 1]`. -/
noncomputable def prefScaleBisectInterval (pref : FinDist α → FinDist α → Prop)
    [DecidableRel (StrictPref pref)] (t_min t_max t_i : FinDist α) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    prefScaleBisectStep pref t_min t_max t_i (prefScaleBisectInterval pref t_min t_max t_i k)

/-- At step `0`, `prefScaleBisectInterval` is `(0, 1)`. -/
@[simp]
theorem prefScaleBisectInterval_zero (pref : FinDist α → FinDist α → Prop)
    [DecidableRel (StrictPref pref)] (t_min t_max t_i : FinDist α) :
    prefScaleBisectInterval pref t_min t_max t_i 0 = (0, 1) := by
  conv_lhs => unfold prefScaleBisectInterval

/-- Recursive unfolding of `prefScaleBisectInterval` at `k + 1`. -/
theorem prefScaleBisectInterval_succ (pref : FinDist α → FinDist α → Prop)
    [DecidableRel (StrictPref pref)] (t_min t_max t_i : FinDist α) (k : ℕ) :
    prefScaleBisectInterval pref t_min t_max t_i (k + 1) =
      prefScaleBisectStep pref t_min t_max t_i
        (prefScaleBisectInterval pref t_min t_max t_i k) := by
  conv_lhs => unfold prefScaleBisectInterval

/-- The scale factor `p_i` output by repaired `PrefScale` after `k` bisection steps (midpoint of
`prefScaleBisectInterval`). -/
noncomputable def prefScaleBisect (pref : FinDist α → FinDist α → Prop)
    [DecidableRel (StrictPref pref)] (t_min t_max t_i : FinDist α) (k : ℕ) : ℝ :=
  ((prefScaleBisectInterval pref t_min t_max t_i k).1 +
    (prefScaleBisectInterval pref t_min t_max t_i k).2) / 2

/-- Definitional unfolding of `prefScaleBisect`. -/
theorem prefScaleBisect_def (pref : FinDist α → FinDist α → Prop)
    [DecidableRel (StrictPref pref)] (t_min t_max t_i : FinDist α) (k : ℕ) :
    prefScaleBisect pref t_min t_max t_i k =
      ((prefScaleBisectInterval pref t_min t_max t_i k).1 +
        (prefScaleBisectInterval pref t_min t_max t_i k).2) / 2 := by unfold prefScaleBisect; rfl

/-- One step of `prefScaleBisectStep` preserves containment of `p_star` inside
`[low, high] ⊆ [0, 1]` and halves the interval width. -/
theorem prefScaleBisectStep_invariant {pref : FinDist α → FinDist α → Prop}
    [DecidableRel (StrictPref pref)]
    (hc : IsCompletePref pref) (ht : IsTransitivePref pref) (hind : IsIndependentPref pref)
    {t_min t_max t_i : FinDist α} (hstrict : StrictPref pref t_max t_min)
    {p_star : ℝ} (hp0 : 0 ≤ p_star) (hp1 : p_star ≤ 1)
    (hstar : Indiff pref t_i (FinDist.mix p_star hp0 hp1 t_min t_max))
    {iv : ℝ × ℝ} (h0 : 0 ≤ iv.1) (hlow : iv.1 ≤ p_star) (hhigh : p_star ≤ iv.2)
    (h1 : iv.2 ≤ 1) :
    let iv' := prefScaleBisectStep pref t_min t_max t_i iv
    0 ≤ iv'.1 ∧ iv'.1 ≤ p_star ∧ p_star ≤ iv'.2 ∧ iv'.2 ≤ 1 ∧
      iv'.2 - iv'.1 ≤ (iv.2 - iv.1) / 2 := by
  dsimp only
  rw [prefScaleBisectStep_def]
  dsimp only
  have hm0 : 0 ≤ (iv.1 + iv.2) / 2 := by linarith
  have hm1 : (iv.1 + iv.2) / 2 ≤ 1 := by linarith
  have hm : 0 ≤ (iv.1 + iv.2) / 2 ∧ (iv.1 + iv.2) / 2 ≤ 1 := ⟨hm0, hm1⟩
  rw [dif_pos hm]
  set m := (iv.1 + iv.2) / 2
  set M := FinDist.mix m hm0 hm1 t_min t_max
  set M_star := FinDist.mix p_star hp0 hp1 t_min t_max
  rw [indiff_iff] at hstar
  have hle_of_rel : pref t_i M → p_star ≤ m := by
    intro htiM
    by_contra hlt
    push Not at hlt
    have hMM := strictPref_mix_of_lt hind hstrict hm0 hm1 hp0 hp1 hlt
    rw [strictPref_iff] at hMM
    exact hMM.2 ((isTransitivePref_iff pref).mp ht M_star t_i M hstar.2 htiM)
  have hge_of_rel : pref M t_i → m ≤ p_star := by
    intro hMti
    by_contra hlt
    push Not at hlt
    have hMM := strictPref_mix_of_lt hind hstrict hp0 hp1 hm0 hm1 hlt
    rw [strictPref_iff] at hMM
    exact hMM.2 ((isTransitivePref_iff pref).mp ht M t_i M_star hMti hstar.1)
  by_cases h1_br : StrictPref pref t_i M
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1_br h]
    have hlt : p_star < m := by
      have h1_rel : pref t_i M := by
        rw [strictPref_iff] at h1_br; exact h1_br.1
      refine lt_of_le_of_ne (hle_of_rel h1_rel) fun heq ↦ ?_
      have hMeq : M = M_star := by dsimp [M, M_star]; congr 1; exact heq.symm
      rw [hMeq, strictPref_iff] at h1_br
      exact h1_br.2 hstar.2
    exact ⟨h0, hlow, hlt.le, hm1, by dsimp [m]; linarith⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1_br]
    by_cases h2_br : StrictPref pref M t_i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2_br h]
      have hgt : m < p_star := by
        have h2_rel : pref M t_i := by
          rw [strictPref_iff] at h2_br; exact h2_br.1
        refine lt_of_le_of_ne (hge_of_rel h2_rel) fun heq ↦ ?_
        have hMeq : M_star = M := by dsimp [M, M_star]; congr 1; exact heq.symm
        rw [← hMeq, strictPref_iff] at h2_br
        exact h2_br.2 hstar.1
      exact ⟨hm0, hgt.le, hhigh, h1, by dsimp [m]; linarith⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2_br]
      rw [strictPref_iff] at h1_br h2_br
      push Not at h1_br h2_br
      have heq : p_star = m := by
        rcases (isCompletePref_iff pref).mp hc t_i M with h | h
        · exact le_antisymm (hle_of_rel h) (hge_of_rel (h1_br h))
        · exact le_antisymm (hle_of_rel (h2_br h)) (hge_of_rel h)
      exact ⟨hm0, heq.ge, heq.le, hm1, by dsimp [m]; linarith⟩

/-- After `k` steps of repaired `PrefScale` bisection, `[low_k, high_k]` remains in `[0, 1]`,
contains `p_star`, and has width at most `(1 / 2) ^ k`. -/
theorem prefScaleBisectInterval_bounds {pref : FinDist α → FinDist α → Prop}
    [DecidableRel (StrictPref pref)]
    (hc : IsCompletePref pref) (ht : IsTransitivePref pref) (hind : IsIndependentPref pref)
    {t_min t_max t_i : FinDist α} (hstrict : StrictPref pref t_max t_min)
    {p_star : ℝ} (hp0 : 0 ≤ p_star) (hp1 : p_star ≤ 1)
    (hstar : Indiff pref t_i (FinDist.mix p_star hp0 hp1 t_min t_max)) (k : ℕ) :
    let iv := prefScaleBisectInterval pref t_min t_max t_i k
    0 ≤ iv.1 ∧ iv.1 ≤ p_star ∧ p_star ≤ iv.2 ∧ iv.2 ≤ 1 ∧ iv.2 - iv.1 ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp [hp0, hp1]
  | succ n ih =>
    rcases ih with ⟨h0, hlow, hhigh, h1, hwidth⟩
    rcases prefScaleBisectStep_invariant hc ht hind hstrict hp0 hp1 hstar h0 hlow hhigh h1 with
      ⟨h0', hlow', hhigh', h1', hw'⟩
    refine ⟨h0', hlow', hhigh', h1', ?_⟩
    rw [prefScaleBisectInterval_succ]
    have hdiv : ((prefScaleBisectInterval pref t_min t_max t_i n).2 -
        (prefScaleBisectInterval pref t_min t_max t_i n).1) / 2 ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]; linarith
    exact le_trans hw' hdiv

/-- Tighter midpoint error bound for repaired `PrefScale`: after `k` bisection steps,
`prefScaleBisect pref t_min t_max t_i k` lies in `[0, 1]` and differs from `p_star` by at most
`(1 / 2 : ℝ) ^ (k + 1)`. -/
theorem abs_prefScaleBisect_sub_le {pref : FinDist α → FinDist α → Prop}
    [DecidableRel (StrictPref pref)]
    (hc : IsCompletePref pref) (ht : IsTransitivePref pref) (hind : IsIndependentPref pref)
    {t_min t_max t_i : FinDist α} (hstrict : StrictPref pref t_max t_min)
    {p_star : ℝ} (hp0 : 0 ≤ p_star) (hp1 : p_star ≤ 1)
    (hstar : Indiff pref t_i (FinDist.mix p_star hp0 hp1 t_min t_max)) (k : ℕ) :
    0 ≤ prefScaleBisect pref t_min t_max t_i k ∧
      prefScaleBisect pref t_min t_max t_i k ≤ 1 ∧
      |prefScaleBisect pref t_min t_max t_i k - p_star| ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  rcases prefScaleBisectInterval_bounds hc ht hind hstrict hp0 hp1 hstar k with
    ⟨h0, hlow, hhigh, h1, hwidth⟩
  rw [prefScaleBisect_def]
  set low := (prefScaleBisectInterval pref t_min t_max t_i k).1
  set high := (prefScaleBisectInterval pref t_min t_max t_i k).2
  refine ⟨by linarith, by linarith, ?_⟩
  have habs : |(low + high) / 2 - p_star| ≤ (high - low) / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hpow : (high - low) / 2 ≤ (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; linarith
  exact le_trans habs hpow

/-- The output `prefScaleBisect pref t_min t_max t_i k` lies in `[0, 1]` and approximates `p_star`
within `ε` whenever `(1 / 2 : ℝ) ^ k < ε`. -/
theorem abs_prefScaleBisect_sub_lt {pref : FinDist α → FinDist α → Prop}
    [DecidableRel (StrictPref pref)]
    (hc : IsCompletePref pref) (ht : IsTransitivePref pref) (hind : IsIndependentPref pref)
    {t_min t_max t_i : FinDist α} (hstrict : StrictPref pref t_max t_min)
    {p_star : ℝ} (hp0 : 0 ≤ p_star) (hp1 : p_star ≤ 1)
    (hstar : Indiff pref t_i (FinDist.mix p_star hp0 hp1 t_min t_max))
    {k : ℕ} {ε : ℝ} (hε : (1 / 2 : ℝ) ^ k < ε) :
    0 ≤ prefScaleBisect pref t_min t_max t_i k ∧
      prefScaleBisect pref t_min t_max t_i k ≤ 1 ∧
      |prefScaleBisect pref t_min t_max t_i k - p_star| < ε := by
  rcases abs_prefScaleBisect_sub_le hc ht hind hstrict hp0 hp1 hstar k with ⟨h0, h1, hle⟩
  have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
    rw [pow_succ]
    have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    linarith
  exact ⟨h0, h1, lt_of_le_of_lt (le_trans hle hpow_le) hε⟩

/-! ### Algorithm 1: `Reward and Discount Design` -/

/-- Line 21 of Algorithm 1: `u_alg(τ) = p(ε) - p(τ)`. -/
noncomputable def algUtility (p : FinDist (List T) → ℝ) (τ : FinDist (List T)) : ℝ :=
  p (FinDist.dirac []) - p τ

/-- Definitional unfolding of `algUtility`. -/
theorem algUtility_def (p : FinDist (List T) → ℝ) (τ : FinDist (List T)) :
    algUtility p τ = p (FinDist.dirac []) - p τ := by unfold algUtility; rfl

/-- At the empty history `FinDist.dirac []`, `algUtility` evaluates to `0`. -/
@[simp]
theorem algUtility_dirac_nil (p : FinDist (List T) → ℝ) :
    algUtility p (FinDist.dirac []) = 0 := by simp [algUtility_def]

/-- Line 25 of Algorithm 1: `r_alg(t) = u_alg([t])`. -/
noncomputable def algReward (p : FinDist (List T) → ℝ) (t : T) : ℝ :=
  algUtility p (FinDist.dirac [t])

/-- Definitional unfolding of `algReward`. -/
theorem algReward_def (p : FinDist (List T) → ℝ) (t : T) :
    algReward p t = algUtility p (FinDist.dirac [t]) := by unfold algReward; rfl

/-- Line 26 of Algorithm 1:
`γ_alg(t) = u_alg([t, t]) / u_alg([t]) - 1`. -/
noncomputable def algDiscount (p : FinDist (List T) → ℝ) (t : T) : ℝ :=
  algUtility p (FinDist.dirac [t, t]) / algUtility p (FinDist.dirac [t]) - 1

/-- Definitional unfolding of `algDiscount`. -/
theorem algDiscount_def (p : FinDist (List T) → ℝ) (t : T) :
    algDiscount p t =
      algUtility p (FinDist.dirac [t, t]) / algUtility p (FinDist.dirac [t]) - 1 := by
  unfold algDiscount; rfl

/-- Reference-outcome discount formula repairing Line 26 of Algorithm 1: given `h_ref` with
`u_alg(h_ref) ≠ 0`, `γ_ref(t) = (u_alg(t :: h_ref) - u_alg([t])) / u_alg(h_ref)`. -/
noncomputable def algDiscountWithRef (p : FinDist (List T) → ℝ) (h_ref : List T) (t : T) : ℝ :=
  (algUtility p (FinDist.dirac (t :: h_ref)) - algUtility p (FinDist.dirac [t])) /
    algUtility p (FinDist.dirac h_ref)

/-- Definitional unfolding of `algDiscountWithRef`. -/
theorem algDiscountWithRef_def (p : FinDist (List T) → ℝ) (h_ref : List T) (t : T) :
    algDiscountWithRef p h_ref t =
      (algUtility p (FinDist.dirac (t :: h_ref)) - algUtility p (FinDist.dirac [t])) /
        algUtility p (FinDist.dirac h_ref) := by unfold algDiscountWithRef; rfl

/-- Correctness of Line 21 of Algorithm 1: if `u` is mixture-affine
representing `pref` with `u(ε) = 0` and `u(τ_min) < u(τ_max)`, and `p(ε), p(τ) ∈ [0, 1]` are
break-even weights, then `algUtility p τ = (u τ_max - u τ_min)⁻¹ * u τ`. -/
theorem algUtility_eq_scaled_utility {pref : FinDist (List T) → FinDist (List T) → Prop}
    {u : FinDist (List T) → ℝ} (hu : IsMixtureAffine u) (hrep : ∀ A B, pref A B ↔ u B ≤ u A)
    {τ_min τ_max : FinDist (List T)} (hminmax : u τ_min < u τ_max)
    (heps : u (FinDist.dirac []) = 0) {p : FinDist (List T) → ℝ}
    (hpe0 : 0 ≤ p (FinDist.dirac [])) (hpe1 : p (FinDist.dirac []) ≤ 1)
    (hpe : Indiff pref (FinDist.dirac [])
      (FinDist.mix (p (FinDist.dirac [])) hpe0 hpe1 τ_min τ_max))
    {τ : FinDist (List T)} (hpt0 : 0 ≤ p τ) (hpt1 : p τ ≤ 1)
    (hpt : Indiff pref τ (FinDist.mix (p τ) hpt0 hpt1 τ_min τ_max)) :
    algUtility p τ = (u τ_max - u τ_min)⁻¹ * u τ := by
  rw [indiff_iff] at hpe hpt
  rw [hrep, hrep] at hpe hpt
  have hue : u (FinDist.dirac []) = u (FinDist.mix (p (FinDist.dirac [])) hpe0 hpe1 τ_min τ_max) :=
    le_antisymm hpe.2 hpe.1
  have hut : u τ = u (FinDist.mix (p τ) hpt0 hpt1 τ_min τ_max) := le_antisymm hpt.2 hpt.1
  rw [isMixtureAffine_iff_binary.mp hu] at hue hut
  rw [heps] at hue
  have hdiff : u τ_max - u τ_min ≠ 0 := sub_ne_zero.mpr hminmax.ne'
  have hrel : (u τ_max - u τ_min) * (p (FinDist.dirac []) - p τ) = u τ := by linarith
  rw [algUtility_def, ← hrel, inv_mul_cancel_left₀ hdiff]

/-- Correctness of Line 25 of Algorithm 1: `algReward p t` recovers
`r t` up to the positive scale factor `(u τ_max - u τ_min)⁻¹`. -/
theorem algReward_eq_scaled_reward {pref : FinDist (List T) → FinDist (List T) → Prop}
    {r γ : T → ℝ} {u : FinDist (List T) → ℝ} (hu : IsMixtureAffine u)
    (hrep : ∀ A B, pref A B ↔ u B ≤ u A)
    (hdirac : ∀ h : List T, u (FinDist.dirac h) = discountedReturn r γ h)
    {τ_min τ_max : FinDist (List T)} (hminmax : u τ_min < u τ_max) {p : FinDist (List T) → ℝ}
    (hpe0 : 0 ≤ p (FinDist.dirac [])) (hpe1 : p (FinDist.dirac []) ≤ 1)
    (hpe : Indiff pref (FinDist.dirac [])
      (FinDist.mix (p (FinDist.dirac [])) hpe0 hpe1 τ_min τ_max))
    (t : T) (hpt0 : 0 ≤ p (FinDist.dirac [t])) (hpt1 : p (FinDist.dirac [t]) ≤ 1)
    (hpt : Indiff pref (FinDist.dirac [t])
      (FinDist.mix (p (FinDist.dirac [t])) hpt0 hpt1 τ_min τ_max)) :
    algReward p t = (u τ_max - u τ_min)⁻¹ * r t := by
  have heps : u (FinDist.dirac []) = 0 := by rw [hdirac [], discountedReturn_nil]
  rw [algReward_def,
    algUtility_eq_scaled_utility hu hrep hminmax heps hpe0 hpe1 hpe hpt0 hpt1 hpt,
    hdirac [t], discountedReturn_singleton]

/-- Correctness of Line 26 of Algorithm 1 when `r t ≠ 0`:
`algDiscount p t = γ t`. -/
theorem algDiscount_eq_discount_of_ne_zero {pref : FinDist (List T) → FinDist (List T) → Prop}
    {r γ : T → ℝ} {u : FinDist (List T) → ℝ} (hu : IsMixtureAffine u)
    (hrep : ∀ A B, pref A B ↔ u B ≤ u A)
    (hdirac : ∀ h : List T, u (FinDist.dirac h) = discountedReturn r γ h)
    {τ_min τ_max : FinDist (List T)} (hminmax : u τ_min < u τ_max) {p : FinDist (List T) → ℝ}
    (hpe0 : 0 ≤ p (FinDist.dirac [])) (hpe1 : p (FinDist.dirac []) ≤ 1)
    (hpe : Indiff pref (FinDist.dirac [])
      (FinDist.mix (p (FinDist.dirac [])) hpe0 hpe1 τ_min τ_max))
    (t : T) (hrt : r t ≠ 0) (hpt0 : 0 ≤ p (FinDist.dirac [t])) (hpt1 : p (FinDist.dirac [t]) ≤ 1)
    (hpt : Indiff pref (FinDist.dirac [t])
      (FinDist.mix (p (FinDist.dirac [t])) hpt0 hpt1 τ_min τ_max))
    (hptt0 : 0 ≤ p (FinDist.dirac [t, t])) (hptt1 : p (FinDist.dirac [t, t]) ≤ 1)
    (hptt : Indiff pref (FinDist.dirac [t, t])
      (FinDist.mix (p (FinDist.dirac [t, t])) hptt0 hptt1 τ_min τ_max)) :
    algDiscount p t = γ t := by
  have hu1 := algUtility_eq_scaled_utility hu hrep hminmax
    (by rw [hdirac [], discountedReturn_nil]) hpe0 hpe1 hpe hpt0 hpt1 hpt
  have hu2 := algUtility_eq_scaled_utility hu hrep hminmax
    (by rw [hdirac [], discountedReturn_nil]) hpe0 hpe1 hpe hptt0 hptt1 hptt
  rw [hdirac [t], discountedReturn_singleton] at hu1
  rw [hdirac [t, t], discountedReturn_cons, discountedReturn_singleton] at hu2
  have hscale_ne : (u τ_max - u τ_min)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hminmax.ne')
  generalize (u τ_max - u τ_min)⁻¹ = c at hu1 hu2 hscale_ne
  rw [algDiscount_def, hu2, hu1]; field_simp; ring

/-- Vanishing-denominator obstruction in Line 26 of Algorithm 1: when
`r t = 0`, both `algUtility p (FinDist.dirac [t]) = 0` and `algUtility p (FinDist.dirac [t, t]) = 0`
vanish, causing `0 / 0` division in `u_alg([t, t]) / u_alg([t]) - 1`. -/
theorem algDiscount_div_zero_of_reward_eq_zero {pref : FinDist (List T) → FinDist (List T) → Prop}
    {r γ : T → ℝ} {u : FinDist (List T) → ℝ} (hu : IsMixtureAffine u)
    (hrep : ∀ A B, pref A B ↔ u B ≤ u A)
    (hdirac : ∀ h : List T, u (FinDist.dirac h) = discountedReturn r γ h)
    {τ_min τ_max : FinDist (List T)} (hminmax : u τ_min < u τ_max) {p : FinDist (List T) → ℝ}
    (hpe0 : 0 ≤ p (FinDist.dirac [])) (hpe1 : p (FinDist.dirac []) ≤ 1)
    (hpe : Indiff pref (FinDist.dirac [])
      (FinDist.mix (p (FinDist.dirac [])) hpe0 hpe1 τ_min τ_max))
    (t : T) (hrt : r t = 0) (hpt0 : 0 ≤ p (FinDist.dirac [t])) (hpt1 : p (FinDist.dirac [t]) ≤ 1)
    (hpt : Indiff pref (FinDist.dirac [t])
      (FinDist.mix (p (FinDist.dirac [t])) hpt0 hpt1 τ_min τ_max))
    (hptt0 : 0 ≤ p (FinDist.dirac [t, t])) (hptt1 : p (FinDist.dirac [t, t]) ≤ 1)
    (hptt : Indiff pref (FinDist.dirac [t, t])
      (FinDist.mix (p (FinDist.dirac [t, t])) hptt0 hptt1 τ_min τ_max)) :
    algUtility p (FinDist.dirac [t]) = 0 ∧ algUtility p (FinDist.dirac [t, t]) = 0 := by
  have hu1 := algUtility_eq_scaled_utility hu hrep hminmax
    (by rw [hdirac [], discountedReturn_nil]) hpe0 hpe1 hpe hpt0 hpt1 hpt
  have hu2 := algUtility_eq_scaled_utility hu hrep hminmax
    (by rw [hdirac [], discountedReturn_nil]) hpe0 hpe1 hpe hptt0 hptt1 hptt
  rw [hdirac [t], discountedReturn_singleton, hrt, mul_zero] at hu1
  rw [hdirac [t, t], discountedReturn_cons, discountedReturn_singleton, hrt, mul_zero,
    add_zero, mul_zero] at hu2
  exact ⟨hu1, hu2⟩

/-- Reference-outcome discount recovery (`algDiscountWithRef`): for any reference history `h_ref`
with `discountedReturn r γ h_ref ≠ 0`, `algDiscountWithRef p h_ref t = γ t` for every `t : T`. -/
theorem algDiscount_recovered_via_reference_outcome
    {pref : FinDist (List T) → FinDist (List T) → Prop}
    {r γ : T → ℝ} {u : FinDist (List T) → ℝ} (hu : IsMixtureAffine u)
    (hrep : ∀ A B, pref A B ↔ u B ≤ u A)
    (hdirac : ∀ h : List T, u (FinDist.dirac h) = discountedReturn r γ h)
    {τ_min τ_max : FinDist (List T)} (hminmax : u τ_min < u τ_max) {p : FinDist (List T) → ℝ}
    (hpe0 : 0 ≤ p (FinDist.dirac [])) (hpe1 : p (FinDist.dirac []) ≤ 1)
    (hpe : Indiff pref (FinDist.dirac [])
      (FinDist.mix (p (FinDist.dirac [])) hpe0 hpe1 τ_min τ_max))
    {h_ref : List T} (href_ne : discountedReturn r γ h_ref ≠ 0)
    (hpref0 : 0 ≤ p (FinDist.dirac h_ref)) (hpref1 : p (FinDist.dirac h_ref) ≤ 1)
    (hpref : Indiff pref (FinDist.dirac h_ref)
      (FinDist.mix (p (FinDist.dirac h_ref)) hpref0 hpref1 τ_min τ_max))
    (t : T) (hpt0 : 0 ≤ p (FinDist.dirac [t])) (hpt1 : p (FinDist.dirac [t]) ≤ 1)
    (hpt : Indiff pref (FinDist.dirac [t])
      (FinDist.mix (p (FinDist.dirac [t])) hpt0 hpt1 τ_min τ_max))
    (hptref0 : 0 ≤ p (FinDist.dirac (t :: h_ref))) (hptref1 : p (FinDist.dirac (t :: h_ref)) ≤ 1)
    (hptref : Indiff pref (FinDist.dirac (t :: h_ref))
      (FinDist.mix (p (FinDist.dirac (t :: h_ref))) hptref0 hptref1 τ_min τ_max)) :
    algDiscountWithRef p h_ref t = γ t := by
  have heps : u (FinDist.dirac []) = 0 := by rw [hdirac [], discountedReturn_nil]
  have hu_ref := algUtility_eq_scaled_utility hu hrep hminmax heps hpe0 hpe1 hpe hpref0 hpref1 hpref
  have hu_t := algUtility_eq_scaled_utility hu hrep hminmax heps hpe0 hpe1 hpe hpt0 hpt1 hpt
  have hu_tref :=
    algUtility_eq_scaled_utility hu hrep hminmax heps hpe0 hpe1 hpe hptref0 hptref1 hptref
  rw [hdirac h_ref] at hu_ref
  rw [hdirac [t], discountedReturn_singleton] at hu_t
  rw [hdirac (t :: h_ref), discountedReturn_cons] at hu_tref
  have hscale_ne : (u τ_max - u τ_min)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hminmax.ne')
  generalize (u τ_max - u τ_min)⁻¹ = c at hu_ref hu_t hu_tref hscale_ne
  rw [algDiscountWithRef_def, hu_tref, hu_t, hu_ref]; field_simp; ring

private lemma indiff_mix_breakEven {pref : FinDist α → FinDist α → Prop}
    {u : FinDist α → ℝ} (hu : IsMixtureAffine u) (hrep : ∀ A B, pref A B ↔ u B ≤ u A)
    {τ_min τ_max τ : FinDist α} (hminmax : u τ_min < u τ_max)
    (hτ_min : pref τ τ_min) (hτ_max : pref τ_max τ) :
    let p_star := (u τ_max - u τ) / (u τ_max - u τ_min)
    0 ≤ p_star ∧ p_star ≤ 1 ∧
      Indiff pref τ (FinDist.mix p_star
        (div_nonneg (sub_nonneg.mpr ((hrep τ_max τ).mp hτ_max)) (sub_pos.mpr hminmax).le)
        ((div_le_one (sub_pos.mpr hminmax)).mpr
          (sub_le_sub_left ((hrep τ τ_min).mp hτ_min) (u τ_max)))
        τ_min τ_max) := by
  have hden_pos : 0 < u τ_max - u τ_min := sub_pos.mpr hminmax
  refine ⟨div_nonneg (sub_nonneg.mpr ((hrep τ_max τ).mp hτ_max)) hden_pos.le,
    (div_le_one hden_pos).mpr (sub_le_sub_left ((hrep τ τ_min).mp hτ_min) (u τ_max)), ?_⟩
  rw [indiff_iff]
  have hden_ne : u τ_max - u τ_min ≠ 0 := hden_pos.ne'
  have hmix_val :
      ((u τ_max - u τ) / (u τ_max - u τ_min)) * u τ_min +
        (1 - (u τ_max - u τ) / (u τ_max - u τ_min)) * u τ_max = u τ := by
    field_simp; ring
  refine ⟨(hrep _ _).mpr ?_, (hrep _ _).mpr ?_⟩ <;>
    rw [isMixtureAffine_iff_binary.mp hu, hmix_val]

/-- End-to-end `ε`-approximation error bound for `algUtility` paired with `prefScaleBisect`:
when `p_approx` evaluates `k` bisection steps of `PrefScale` with `(1 / 2 : ℝ) ^ k < ε` and both
`FinDist.dirac []` and `τ` are bracketed between `τ_min` and `τ_max`, `algUtility p_approx τ`
approximates `(u τ_max - u τ_min)⁻¹ * u τ` within `ε`. -/
theorem abs_algUtility_prefScaleBisect_sub_lt
    {pref : FinDist (List T) → FinDist (List T) → Prop} [DecidableRel (StrictPref pref)]
    {u : FinDist (List T) → ℝ} (hu : IsMixtureAffine u) (hrep : ∀ A B, pref A B ↔ u B ≤ u A)
    {τ_min τ_max : FinDist (List T)} (hminmax : u τ_min < u τ_max)
    (heps : u (FinDist.dirac []) = 0)
    (heps_min : pref (FinDist.dirac []) τ_min) (heps_max : pref τ_max (FinDist.dirac []))
    {k : ℕ} {p_approx : FinDist (List T) → ℝ}
    (hp_approx : ∀ σ, p_approx σ = prefScaleBisect pref τ_min τ_max σ k)
    {τ : FinDist (List T)} (hτ_min : pref τ τ_min) (hτ_max : pref τ_max τ)
    {ε : ℝ} (hε : (1 / 2 : ℝ) ^ k < ε) :
    |algUtility p_approx τ - (u τ_max - u τ_min)⁻¹ * u τ| < ε := by
  rcases (isVNMPreference_iff_four_axioms pref).mp
    (isVNMPreference_of_representsPreference_of_isAffineMap hrep hu) with ⟨hc, ht, hind, _⟩
  have hstrict : StrictPref pref τ_max τ_min := by
    rw [strictPref_iff, hrep, hrep]
    exact ⟨hminmax.le, not_le.mpr hminmax⟩
  obtain ⟨hpe0, hpe1, hpe⟩ := indiff_mix_breakEven hu hrep hminmax heps_min heps_max
  obtain ⟨hpt0, hpt1, hpt⟩ := indiff_mix_breakEven hu hrep hminmax hτ_min hτ_max
  set p_e := (u τ_max - u (FinDist.dirac [])) / (u τ_max - u τ_min)
  set p_t := (u τ_max - u τ) / (u τ_max - u τ_min)
  have he_err := (abs_prefScaleBisect_sub_le hc ht hind hstrict hpe0 hpe1 hpe k).2.2
  have ht_err := (abs_prefScaleBisect_sub_le hc ht hind hstrict hpt0 hpt1 hpt k).2.2
  have hdiff_exact : p_e - p_t = (u τ_max - u τ_min)⁻¹ * u τ := by
    dsimp only [p_e, p_t]; rw [heps, sub_zero, ← sub_div, sub_sub_cancel, div_eq_inv_mul]
  set me := prefScaleBisect pref τ_min τ_max (FinDist.dirac []) k
  set mt := prefScaleBisect pref τ_min τ_max τ k
  rw [algUtility_def, hp_approx (FinDist.dirac []), hp_approx τ, ← hdiff_exact]
  have htri : |(me - mt) - (p_e - p_t)| ≤ |me - p_e| + |mt - p_t| := by
    rw [show (me - mt) - (p_e - p_t) = (me - p_e) - (mt - p_t) by ring]
    exact abs_sub _ _
  have hsum_pow : (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by
    rw [pow_succ]; ring
  exact lt_of_le_of_lt (le_trans htri (by linarith [hsum_pow])) hε

/-- End-to-end `ε`-approximation error bound for `algReward` paired with `prefScaleBisect`:
when `p_approx` evaluates `k` bisection steps of `PrefScale` with `(1 / 2 : ℝ) ^ k < ε` and both
`FinDist.dirac []` and `FinDist.dirac [t]` are bracketed between `τ_min` and `τ_max`,
`algReward p_approx t` approximates `(u τ_max - u τ_min)⁻¹ * r t` within `ε`. -/
theorem abs_algReward_prefScaleBisect_sub_lt
    {pref : FinDist (List T) → FinDist (List T) → Prop} [DecidableRel (StrictPref pref)]
    {r γ : T → ℝ} {u : FinDist (List T) → ℝ} (hu : IsMixtureAffine u)
    (hrep : ∀ A B, pref A B ↔ u B ≤ u A)
    (hdirac : ∀ h : List T, u (FinDist.dirac h) = discountedReturn r γ h)
    {τ_min τ_max : FinDist (List T)} (hminmax : u τ_min < u τ_max)
    (heps_min : pref (FinDist.dirac []) τ_min) (heps_max : pref τ_max (FinDist.dirac []))
    {k : ℕ} {p_approx : FinDist (List T) → ℝ}
    (hp_approx : ∀ σ, p_approx σ = prefScaleBisect pref τ_min τ_max σ k)
    (t : T) (ht_min : pref (FinDist.dirac [t]) τ_min) (ht_max : pref τ_max (FinDist.dirac [t]))
    {ε : ℝ} (hε : (1 / 2 : ℝ) ^ k < ε) :
    |algReward p_approx t - (u τ_max - u τ_min)⁻¹ * r t| < ε := by
  have h := abs_algUtility_prefScaleBisect_sub_lt hu hrep hminmax
    (by rw [hdirac [], discountedReturn_nil]) heps_min heps_max hp_approx ht_min ht_max hε
  rw [hdirac [t], discountedReturn_singleton] at h
  rw [algReward_def]; exact h

/-- Non-vacuity witness on `T = Bool`: exhibits a concrete mixture-affine expected discounted
return preference relation with non-constant reward `r` (`r t ≠ 0` for all `t`), non-constant
discount `γ : Bool → (0, 1)`, reference extremes `τ_min ≺ τ_max`, and break-even weights `p`
jointly satisfying all hypotheses of `algReward_eq_scaled_reward` and
`algDiscount_eq_discount_of_ne_zero`. -/
theorem nonvacuity_constructive_algorithm_witness :
    ∃ (pref : FinDist (List Bool) → FinDist (List Bool) → Prop)
      (r γ : Bool → ℝ) (u : FinDist (List Bool) → ℝ)
      (τ_min τ_max : FinDist (List Bool)) (p : FinDist (List Bool) → ℝ),
      IsMixtureAffine u ∧ (∀ A B, pref A B ↔ u B ≤ u A) ∧
      (∀ h : List Bool, u (FinDist.dirac h) = discountedReturn r γ h) ∧ u τ_min < u τ_max ∧
      (∃ (hpe0 : 0 ≤ p (FinDist.dirac [])) (hpe1 : p (FinDist.dirac []) ≤ 1),
        Indiff pref (FinDist.dirac [])
          (FinDist.mix (p (FinDist.dirac [])) hpe0 hpe1 τ_min τ_max)) ∧
      (∀ t : Bool, r t ≠ 0 ∧
        (∃ (hpt0 : 0 ≤ p (FinDist.dirac [t])) (hpt1 : p (FinDist.dirac [t]) ≤ 1),
          Indiff pref (FinDist.dirac [t])
            (FinDist.mix (p (FinDist.dirac [t])) hpt0 hpt1 τ_min τ_max)) ∧
        (∃ (hptt0 : 0 ≤ p (FinDist.dirac [t, t])) (hptt1 : p (FinDist.dirac [t, t]) ≤ 1),
          Indiff pref (FinDist.dirac [t, t])
            (FinDist.mix (p (FinDist.dirac [t, t])) hptt0 hptt1 τ_min τ_max)) ∧
        algReward p t = (u τ_max - u τ_min)⁻¹ * r t ∧ algDiscount p t = γ t) := by
  let r : Bool → ℝ := fun b ↦ if b then 1 else 2
  let γ : Bool → ℝ := fun b ↦ if b then (1 / 2 : ℝ) else (1 / 4 : ℝ)
  let u : FinDist (List Bool) → ℝ := FinDist.expect (discountedReturn r γ)
  let pref : FinDist (List Bool) → FinDist (List Bool) → Prop := fun A B ↦ u B ≤ u A
  let τ_min : FinDist (List Bool) := FinDist.dirac []
  let τ_max : FinDist (List Bool) := FinDist.dirac [false, false]
  let p : FinDist (List Bool) → ℝ := fun τ ↦ (5 / 2 - u τ) / (5 / 2)
  have hu : IsMixtureAffine u := isMixtureAffine_expect (discountedReturn r γ)
  have hrep : ∀ A B, pref A B ↔ u B ≤ u A := fun _ _ ↦ Iff.rfl
  have hdirac : ∀ h : List Bool, u (FinDist.dirac h) = discountedReturn r γ h :=
    FinDist.expect_dirac (discountedReturn r γ)
  have hmin_val : u τ_min = 0 := by rw [hdirac [], discountedReturn_nil]
  have hmax_val : u τ_max = 5 / 2 := by
    rw [hdirac [false, false], discountedReturn_cons, discountedReturn_singleton]
    dsimp [r, γ]; norm_num
  have hminmax : u τ_min < u τ_max := by linarith
  have hbreak : ∀ τ : FinDist (List Bool), 0 ≤ u τ → u τ ≤ 5 / 2 →
      ∃ (hp0 : 0 ≤ p τ) (hp1 : p τ ≤ 1),
        Indiff pref τ (FinDist.mix (p τ) hp0 hp1 τ_min τ_max) := by
    intro τ hτ0 hτ1
    refine ⟨by dsimp [p]; linarith, by dsimp [p]; linarith, ?_⟩
    rw [indiff_iff]
    rw [hrep, hrep, isMixtureAffine_iff_binary.mp hu, hmin_val, hmax_val]
    have hval : p τ * 0 + (1 - p τ) * (5 / 2) = u τ := by dsimp [p]; ring
    rw [hval]; exact ⟨le_rfl, le_rfl⟩
  obtain ⟨hpe0, hpe1, hpe⟩ :=
    hbreak (FinDist.dirac []) (by rw [hmin_val]) (by rw [hmin_val]; norm_num)
  refine ⟨pref, r, γ, u, τ_min, τ_max, p, hu, hrep, hdirac, hminmax, ⟨hpe0, hpe1, hpe⟩, ?_⟩
  intro t
  have hrt : r t ≠ 0 := by cases t <;> simp [r]
  have hu_t : 0 ≤ u (FinDist.dirac [t]) ∧ u (FinDist.dirac [t]) ≤ 5 / 2 := by
    rw [hdirac [t], discountedReturn_singleton]; cases t <;> simp [r] <;> norm_num
  have hu_tt : 0 ≤ u (FinDist.dirac [t, t]) ∧ u (FinDist.dirac [t, t]) ≤ 5 / 2 := by
    rw [hdirac [t, t], discountedReturn_cons, discountedReturn_singleton]
    cases t <;> simp [r, γ] <;> norm_num
  obtain ⟨hpt0, hpt1, hpt⟩ := hbreak (FinDist.dirac [t]) hu_t.1 hu_t.2
  obtain ⟨hptt0, hptt1, hptt⟩ := hbreak (FinDist.dirac [t, t]) hu_tt.1 hu_tt.2
  exact ⟨hrt, ⟨hpt0, hpt1, hpt⟩, ⟨hptt0, hptt1, hptt⟩,
    algReward_eq_scaled_reward hu hrep hdirac hminmax hpe0 hpe1 hpe t hpt0 hpt1 hpt,
    algDiscount_eq_discount_of_ne_zero hu hrep hdirac hminmax hpe0 hpe1 hpe t hrt
      hpt0 hpt1 hpt hptt0 hptt1 hptt⟩

end ConstructiveAlgorithm

end Papers.arxiv_2212_10420

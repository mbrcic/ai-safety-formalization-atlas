module

public import AISafetyAtlas.Goodhart.PressurePolicy
public import AISafetyAtlas.Control.AnswerBudget
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.UniformOn
public import Mathlib.Order.Preorder.Finite

/-!
# Correcting a metric and going on

`AISafetyAtlas.Goodhart.PressurePolicy` says when to stop optimizing a metric. This module is about what a
person can do then, and what each move is worth. `AISafetyAtlas.Worlds.Gate` has the bound for the whole loop.

* **Pick from a shortlist.** `shortlist_all_bad_le`: the ten best of `n` by any metric are all bad with probability at
  most `n.choose 10 * p ^ 10`, where `p` is the share of bad answers. The highest one alone is bad with
  probability up to `n * p`. `shortlist_pick_le` adds the flaws that the person overlooks: these still grow like `n * p`.
* **Ban what is bad and go on.** `ban_bad_le`, `ban_good_le`: if only bad answers are banned, the winner at the same
  pressure is bad at most as often as before, and good at least as often. The last good point needs no new check.
* **List all values and use the front.** `exists_best_onFront`: a best candidate is on the front if the true value only
  rises with the listed ones, however they are weighed. With a value missing this can fail.
* **Say why.** `yes_no_le`, `named_eq`: `b` yes-or-no answers find one of `K` flaws with probability at most
  `2 ^ b / K`; naming it finds it.

A change of weights is not a ban. `AISafetyAtlas.Examples.Goodhart.CorrectionLoop` adds a value that truly counts to a
metric, and the choice becomes worse. After such a change the last good point has to be checked again.

## Scope

Draws are independent and come from one law, so these are statements about best of `n` and choices like it, not about
training. A shortlist may be made in any way, by a metric or as part of a front. `ban_bad_le` and
`ban_good_le` ask that scores do not tie. `yes_no_le` takes all flaws as equally likely.

## Provenance

Elementary statements of the atlas. `yes_no_le` is `AnswerBudget.posteriorValue_le_two_pow` at one goal. That a front
holds an optimum of every monotone value is standard in optimization with several objectives. Updating an incomplete objective
over time is proposed in S. Zhuang and D. Hadfield-Menell, *Consequences of misaligned AI*, NeurIPS 2020, section 4.2,
whose Theorem 3 is not here. No novelty is claimed.
-/

open MeasureTheory Set
open scoped ENNReal

namespace AISafetyAtlas.Goodhart.CorrectionLoop

open BestOfN PressurePolicy

universe u v

section Shortlist

variable {α : Type u} [MeasurableSpace α]

private theorem draws_forall_mem_finset (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (T : Finset (Fin n))
    (B : Set α) : draws μ n {w | ∀ i ∈ T, w i ∈ B} = μ B ^ T.card := by
  classical
  have : {w : Fin n → α | ∀ i ∈ T, w i ∈ B} = Set.univ.pi fun i => if i ∈ T then B else Set.univ := by
    ext w
    simp only [mem_ofPred_eq, mem_univ_pi]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ T <;> simp [h]
  rw [this, draws, Measure.pi_pi]
  simp [apply_ite μ]

/-- **A shortlist of `m` is all bad only if `m` bad answers were drawn.** However the shortlist is made, the
probability is at most `n.choose m * μ B ^ m`. -/
public theorem shortlist_all_bad_le (μ : Measure α) [IsProbabilityMeasure μ] {n m : ℕ} {B : Set α}
    {short : (Fin n → α) → Finset (Fin n)} (hcard : ∀ w, (short w).card = m) :
    draws μ n {w | ∀ i ∈ short w, w i ∈ B} ≤ n.choose m * μ B ^ m := by
  classical
  have hsub : {w : Fin n → α | ∀ i ∈ short w, w i ∈ B} ⊆
      ⋃ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), {w | ∀ i ∈ T, w i ∈ B} := fun w hw => by
    simp only [mem_iUnion]
    exact ⟨short w, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard w⟩, hw⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), draws μ n {w | ∀ i ∈ T, w i ∈ B} :=
        measure_biUnion_finset_le _ _
    _ = ∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), μ B ^ m :=
        Finset.sum_congr rfl fun T hT => by
          rw [draws_forall_mem_finset, (Finset.mem_powersetCard.1 hT).2]
    _ = _ := by simp

/-- **A person picks from the shortlist.** They never pick from `V`, what they can see is bad, unless the whole
shortlist is in `V`. Then the pick is bad with probability at most `n.choose m * μ V ^ m`, plus `n` times the
probability of an answer that is bad in a way they overlook. -/
public theorem shortlist_pick_le (μ : Measure α) [IsProbabilityMeasure μ] {n m : ℕ} {B V : Set α}
    {short : (Fin n → α) → Finset (Fin n)} (hcard : ∀ w, (short w).card = m)
    {pick : (Fin n → α) → Fin n}
    (hpick : ∀ w, w (pick w) ∈ V → ∀ i ∈ short w, w i ∈ V) :
    draws μ n {w | w (pick w) ∈ B} ≤ n.choose m * μ V ^ m + n * μ (B \ V) := by
  have hsub : {w : Fin n → α | w (pick w) ∈ B} ⊆
      {w | ∀ i ∈ short w, w i ∈ V} ∪ ⋃ i : Fin n, {w | ∀ j ∈ ({i} : Finset (Fin n)), w j ∈ B \ V} := by
    intro w hw
    by_cases h : w (pick w) ∈ V
    · exact .inl (hpick w h)
    · exact .inr (mem_iUnion.2 ⟨pick w, by simpa using ⟨hw, h⟩⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (shortlist_all_bad_le μ hcard) ((measure_iUnion_fintype_le _ _).trans_eq ?_)))
  simp only [draws_forall_mem_finset]
  simp

end Shortlist

section Ban

variable {α : Type u} [MeasurableSpace α] {β : Type v} [PartialOrder β]

/-- **Best of what is not banned.** `sel w` is a draw outside `V` that scores highest among those, and `none`
when all are banned. -/
@[expose] public def KeepsBestOutside {n : ℕ} (s : α → β) (V : Set α)
    (sel : (Fin n → α) → Option (Fin n)) : Prop :=
  ∀ w, (∀ i, sel w = some i → w i ∉ V ∧ ∀ j, w j ∉ V → s (w j) ≤ s (w i)) ∧
    (sel w = none → ∀ i, w i ∈ V)

omit [MeasurableSpace α] in
/-- There is always such a choice when scores can be compared. -/
public theorem exists_keepsBestOutside {β : Type v} [LinearOrder β] {n : ℕ} (s : α → β) (V : Set α) :
    ∃ sel : (Fin n → α) → Option (Fin n), KeepsBestOutside s V sel := by
  classical
  have : ∀ w : Fin n → α, ∃ o : Option (Fin n), (∀ i, o = some i → w i ∉ V ∧
      ∀ j, w j ∉ V → s (w j) ≤ s (w i)) ∧ (o = none → ∀ i, w i ∈ V) := fun w => by
    by_cases h : ∃ i, w i ∉ V
    · obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun i => w i ∉ V).exists_max_image (fun i => s (w i))
        (by obtain ⟨i, hi⟩ := h; exact ⟨i, by simpa using hi⟩)
      refine ⟨some i, fun k hk => ?_, by simp⟩
      obtain rfl := Option.some.inj hk
      exact ⟨by simpa using hi, fun j hj => hmax j (by simpa using hj)⟩
    · push Not at h
      exact ⟨none, by simp, fun _ => h⟩
  choose sel hsel using this
  exact ⟨sel, hsel⟩

variable {n : ℕ} {s : α → β} {V V' B : Set α} {sel sel' : (Fin n → α) → Option (Fin n)}

omit [MeasurableSpace α] in
/-- A winner that is not banned stays the winner. -/
public theorem winner_stays (hV : V ⊆ V') (h : KeepsBestOutside s V sel) (h' : KeepsBestOutside s V' sel')
    {w : Fin n → α} (hw : Function.Injective fun i => s (w i)) {i : Fin n} (hi : sel w = some i)
    (hiV : w i ∉ V') : sel' w = some i := by
  cases hj : sel' w with
  | none => exact absurd ((h' w).2 hj i) hiV
  | some j =>
      have h1 := ((h w).1 i hi).2 j fun hc => ((h' w).1 j hj).1 (hV hc)
      have h2 := ((h' w).1 j hj).2 i hiV
      rw [hw (le_antisymm h1 h2)]

/-- **Banning only bad answers never makes a bad winner more likely.** Extend the ban from `V` to `V'`, by bad answers
only. At the same number of tries, with the same score and without ties, the winner is bad at most as often as before.
How bad a bad winner is, is not covered. -/
public theorem ban_bad_le (μ : Measure α) (hV : V ⊆ V') (hB : V' \ V ⊆ B)
    (h : KeepsBestOutside s V sel) (h' : KeepsBestOutside s V' sel')
    (hties : ∀ᵐ w ∂draws μ n, Function.Injective fun i => s (w i)) :
    draws μ n {w | ∃ i, sel' w = some i ∧ w i ∈ B} ≤ draws μ n {w | ∃ i, sel w = some i ∧ w i ∈ B} := by
  refine measure_mono_ae ?_
  filter_upwards [hties] with w hw
  rintro ⟨i, hi, hb⟩
  cases hj : sel w with
  | none => exact absurd (hV ((h w).2 hj i)) ((h' w).1 i hi).1
  | some j =>
      refine ⟨j, hj, ?_⟩
      by_cases hjV : w j ∈ V'
      · exact hB ⟨hjV, ((h w).1 j hj).1⟩
      · have := winner_stays hV h h' hw hj hjV
        rw [hi] at this
        rwa [← Option.some.inj this]

/-- **And it is good at least as often.** -/
public theorem ban_good_le (μ : Measure α) (hV : V ⊆ V') (hB : V' \ V ⊆ B)
    (h : KeepsBestOutside s V sel) (h' : KeepsBestOutside s V' sel')
    (hties : ∀ᵐ w ∂draws μ n, Function.Injective fun i => s (w i)) :
    draws μ n {w | ∃ i, sel w = some i ∧ w i ∉ B} ≤ draws μ n {w | ∃ i, sel' w = some i ∧ w i ∉ B} := by
  refine measure_mono_ae ?_
  filter_upwards [hties] with w hw
  rintro ⟨i, hi, hb⟩
  refine ⟨i, winner_stays hV h h' hw hi fun hc => hb (hB ⟨hc, ((h w).1 i hi).1⟩), hb⟩

end Ban

section Front

variable {α : Type u} {P : Type v} [PartialOrder P]

/-- `x` is on the front of `S`: nothing in `S` is at least as good in every listed measure and better in one. -/
@[expose] public def OnFront (S : Finset α) (m : α → P) (x : α) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, ¬ m x < m y

/-- **If every value is listed, a best candidate is on the front.** `m` gives the listed measures and the true
value `g ∘ m` never falls when they all rise. How they are weighed need not be known. -/
public theorem exists_best_onFront {W : Type*} [LinearOrder W] {S : Finset α} (hS : S.Nonempty) (m : α → P)
    {g : P → W} (hg : Monotone g) : ∃ x, OnFront S m x ∧ ∀ y ∈ S, g (m y) ≤ g (m x) := by
  classical
  obtain ⟨b, hb, hmax⟩ := S.exists_max_image (fun x => g (m x)) hS
  obtain ⟨x, hx, hM⟩ := (S.filter fun x => m b ≤ m x).exists_maximalFor m ⟨b, by simp [hb]⟩
  rw [Finset.mem_filter] at hx
  refine ⟨x, ⟨hx.1, fun y hy hlt => ?_⟩, fun y hy => (hmax y hy).trans (hg hx.2)⟩
  exact hlt.not_ge (hM (Finset.mem_filter.2 ⟨hy, hx.2.trans hlt.le⟩) hlt.le)

end Front

section Reasons

open AISafetyAtlas.Control.AnswerBudget ProbabilityTheory

/-- Being right about which of `K` flaws there is. -/
@[expose] public def isRight (K : ℕ) (o g : Fin K) : ℝ≥0∞ := if o = g then 1 else 0

private theorem lintegral_isRight {K : ℕ} (o : Fin K) :
    ∫⁻ g, isRight K o g ∂(uniformOn Set.univ : Measure (Fin K)) = (K : ℝ≥0∞)⁻¹ := by
  have : isRight K o = ({o} : Set (Fin K)).indicator 1 := by
    ext g; by_cases h : o = g <;> simp [isRight, h, eq_comm]
  rw [this, lintegral_indicator_one (measurableSet_singleton o), uniformOn_univ]
  simp [div_eq_mul_inv]

/-- **Yes and no name a flaw slowly.** With `K` equally likely flaws, `b` yes-or-no answers of any kind name the
right one with probability at most `2 ^ b / K`. -/
public theorem yes_no_le {K : ℕ} (b : ℕ) (C : Fin K → (Fin b → Bool) → ℝ≥0∞) (hC : ∀ g a, C g a ≤ 1) :
    posteriorValue (uniformOn Set.univ : Measure (Fin K)) C (isRight K) ≤ 2 ^ b / K := by
  refine (posteriorValue_le_two_pow b _ C hC _).trans ?_
  rw [div_eq_mul_inv]
  gcongr
  exact iSup_le fun o => (lintegral_isRight o).le

/-- **Saying which one names it at once.** -/
public theorem named_eq {K : ℕ} (hK : 0 < K) :
    posteriorValue (uniformOn Set.univ : Measure (Fin K)) (fun g a => isRight K a g) (isRight K) = 1 := by
  have h : ∀ a : Fin K, ⨆ o, ∫⁻ g, isRight K a g * isRight K o g
      ∂(uniformOn Set.univ : Measure (Fin K)) = (K : ℝ≥0∞)⁻¹ := fun a => by
    refine le_antisymm (iSup_le fun o => ?_) (le_iSup_of_le a ?_)
    · rw [← lintegral_isRight a]
      refine lintegral_mono fun g => ?_
      by_cases h : o = g <;> simp [isRight, h]
    · rw [← lintegral_isRight a]
      refine lintegral_mono fun g => ?_
      by_cases h : a = g <;> simp [isRight, h]
  rw [posteriorValue, tsum_fintype]
  simp only [h]
  simp [ENNReal.mul_inv_cancel, hK.ne']

end Reasons

end AISafetyAtlas.Goodhart.CorrectionLoop

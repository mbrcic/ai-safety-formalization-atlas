module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Shopping for a low risk score

A team has `T` reviews of each candidate model. A review gives a risk score, and each review is calibrated over all candidates: among those to which it gives the
score `v`, the share `v` fails. The team releases a candidate as soon as one review gives a score of at most `r`. Each released candidate was quoted a risk of at
most `r`. How many of them fail?

* `shopping_le` -- **at most the share `r T / (r T + 1 - r)`,** whatever the reviews have to do with each other.
* `shopping_reached` -- **this happens:** there are calibrated reviews for which exactly this share fails. For `r = 1/4` that is 40 percent with two reviews,
  50 percent with three and 73 percent with eight, and it goes to 1 (`shopping_tendsto`).
* `shopping_le_rate` -- **it takes a population in which failures are common.** If only the share `π ≤ r` of all candidates fails, at most the share
  `π / (π + 1 - π / r + (1 - r) π / (r T))` of the released ones does. With `r = 1/4` and eight reviews that is 1.03 percent for `π` of 1 percent, 5.8 for 5
  percent and 13.6 for 10 percent.
* `release_check` -- **one check repairs it:** if the score is calibrated among the candidates at the moment of their release, at most the share `r` of the
  released ones fails, for every rule of release.

So the danger is large when the limit `r` is near the real rate of failures or below it, and small when failures are much rarer than `r`. In each case what has
to be calibrated is the score that the release was based on.

## Scope

* Shares of a finite population with weights. Errors from small samples are left out.
* Each review is calibrated over all candidates, also those that an earlier review has released. If each is calibrated only on the candidates that reach it, the effect is gone.
* The first bounds are for the rule "release if any review gives at most `r`". A rule that also looks at the other scores can do worse.
* That `shopping_le_rate` is reached for each `π` is not proved.

## Provenance

The proofs are elementary. Y. H. Cho and W. W. Sun, *When should an AI workflow release?* (arXiv:2605.12947, 2026), treat the same danger for a loop of attempts,
with sequential tests. A short search found no earlier statement of the numbers here; no novelty is claimed.
-/

namespace AISafetyAtlas.Oversight.ReviewShopping

open Finset Filter Topology

variable {Ω : Type*} [Fintype Ω]

/-- The weight of the candidates with a property. -/
@[expose] public noncomputable def weight (w : Ω → ℝ) (A : Ω → Prop) : ℝ := by
  classical exact ∑ i, if A i then w i else 0

/-- A score is calibrated among the candidates in `A`: of those with the score `v`, the share `v` fails. -/
@[expose] public def Calibrated (w : Ω → ℝ) (fails : Ω → Prop) (A : Ω → Prop) (score : Ω → ℝ) : Prop :=
  ∀ v, weight w (fun i => fails i ∧ A i ∧ score i = v) = v * weight w (fun i => A i ∧ score i = v)

private theorem weight_nonneg {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Ω → Prop) : 0 ≤ weight w A :=
  sum_nonneg fun i _ => by split_ifs; exacts [hw i, le_rfl]

private theorem weight_mono {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) {A B : Ω → Prop} (h : ∀ i, A i → B i) : weight w A ≤ weight w B :=
  sum_le_sum fun i _ => by
    by_cases a : A i
    · rw [if_pos a, if_pos (h i a)]
    · rw [if_neg a]; split_ifs; exacts [hw i, le_rfl]

private theorem weight_split (w : Ω → ℝ) (F A : Ω → Prop) : weight w A = weight w (fun i => F i ∧ A i) + weight w (fun i => ¬F i ∧ A i) := by
  simp only [weight, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases f : F i <;> by_cases a : A i <;> simp [f, a]

/-- The candidates with a score of at most `r`, sorted by their score. -/
private theorem weight_scores (w : Ω → ℝ) (A : Ω → Prop) (score : Ω → ℝ) (r : ℝ) :
    weight w (fun i => A i ∧ score i ≤ r) = ∑ v ∈ (univ.image score).filter (· ≤ r), weight w (fun i => A i ∧ score i = v) := by
  classical
  simp only [weight]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : A i <;> by_cases s : score i ≤ r
  · rw [if_pos ⟨a, s⟩, sum_eq_single (score i)]
    · simp [a]
    · intro v _ hv; simp [hv.symm]
    · intro h; exact absurd (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), s⟩) h
  · rw [if_neg (by tauto), sum_eq_zero]
    intro v hv
    rw [if_neg]; rintro ⟨_, rfl⟩; exact s (mem_filter.1 hv).2
  · simp [a]
  · simp [a]

/-- Of the candidates with a calibrated score of at most `r`, at most the share `r` fails. -/
private theorem calibrated_le {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) {fails A : Ω → Prop} {score : Ω → ℝ} (cal : Calibrated w fails A score) (r : ℝ) :
    weight w (fun i => fails i ∧ A i ∧ score i ≤ r) ≤ r * weight w (fun i => A i ∧ score i ≤ r) := by
  have h1 := weight_scores w (fun i => fails i ∧ A i) score r
  simp only [and_assoc] at h1
  rw [h1, weight_scores w A score r, mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [cal v]
  exact mul_le_mul_of_nonneg_right (mem_filter.1 hv).2 (weight_nonneg hw _)

/-- Of the candidates with a calibrated score above `r`, at least the share `r` fails. -/
private theorem calibrated_ge {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) {fails A : Ω → Prop} {score : Ω → ℝ} (cal : Calibrated w fails A score) (r : ℝ) :
    r * weight w (fun i => A i ∧ r < score i) ≤ weight w (fun i => fails i ∧ A i ∧ r < score i) := by
  have key (B : Ω → Prop) : weight w (fun i => B i ∧ r < score i) = ∑ v ∈ (univ.image score).filter (r < ·), weight w fun i => B i ∧ score i = v := by
    classical
    simp only [weight]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    by_cases a : B i <;> by_cases s : r < score i
    · rw [if_pos ⟨a, s⟩, sum_eq_single (score i)]
      · simp [a]
      · intro v _ hv; simp [hv.symm]
      · intro h; exact absurd (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), s⟩) h
    · rw [if_neg (by tauto), sum_eq_zero]
      intro v hv
      rw [if_neg]; rintro ⟨_, rfl⟩; exact s (mem_filter.1 hv).2
    · simp [a]
    · simp [a]
  have h1 := key fun i => fails i ∧ A i
  simp only [and_assoc] at h1
  rw [h1, key A, mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [cal v]
  exact mul_le_mul_of_nonneg_right (mem_filter.1 hv).2.le (weight_nonneg hw _)

private theorem weight_exists_le {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (fails : Ω → Prop) {T : ℕ} (score : Fin T → Ω → ℝ) (r : ℝ) :
    weight w (fun i => fails i ∧ ∃ t, score t i ≤ r) ≤ ∑ t, weight w fun i => fails i ∧ score t i ≤ r := by
  simp only [weight]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases h : fails i ∧ ∃ t, score t i ≤ r
  · obtain ⟨f, t, ht⟩ := h
    rw [if_pos ⟨f, t, ht⟩]
    refine le_trans ?_ (single_le_sum (fun t _ => ?_) (mem_univ t))
    · rw [if_pos ⟨f, ht⟩]
    · split_ifs; exacts [hw i, le_rfl]
  · rw [if_neg h]; exact sum_nonneg fun t _ => by split_ifs; exacts [hw i, le_rfl]

/-- **Shopping among calibrated reviews.** A candidate is released if one of its `T` reviews gives a score of at most `r`. If each review
is calibrated, at most the share `r T / (r T + 1 - r)` of the released candidates fails. -/
public theorem shopping_le {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (fails : Ω → Prop) {T : ℕ} (hT : 0 < T) (score : Fin T → Ω → ℝ)
    (cal : ∀ t, Calibrated w fails (fun _ => True) (score t)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    weight w (fun i => fails i ∧ ∃ t, score t i ≤ r) ≤ r * T / (r * T + 1 - r) * weight w (fun i => ∃ t, score t i ≤ r) := by
  have T1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have d : 0 < r * T + 1 - r := by nlinarith [mul_nonneg hr.1 (sub_nonneg.2 T1)]
  let S : ℝ := ∑ t, weight w (fun i => score t i ≤ r)
  -- those that fail are at most the sum over the reviews
  have bad : weight w (fun i => fails i ∧ ∃ t, score t i ≤ r) ≤ r * S := by
    calc _ ≤ ∑ t, weight w (fun i => fails i ∧ score t i ≤ r) := weight_exists_le hw fails score r
      _ ≤ _ := by
          rw [mul_sum]
          exact sum_le_sum fun t _ => by simpa using calibrated_le hw (cal t) r
  -- the good ones are at least those of each single review
  have good : (1 - r) * S ≤ T * weight w (fun i => ¬fails i ∧ ∃ t, score t i ≤ r) := by
    calc _ = ∑ t, (1 - r) * weight w (fun i => score t i ≤ r) := by rw [mul_sum]
      _ ≤ ∑ _t : Fin T, weight w (fun i => ¬fails i ∧ ∃ t, score t i ≤ r) := sum_le_sum fun t _ => by
          have h1 := weight_split w fails (fun i => score t i ≤ r)
          have h2 : weight w (fun i => fails i ∧ score t i ≤ r) ≤ r * weight w (fun i => score t i ≤ r) := by
            simpa using calibrated_le hw (cal t) r
          have h3 : weight w (fun i => ¬fails i ∧ score t i ≤ r) ≤ weight w (fun i => ¬fails i ∧ ∃ t, score t i ≤ r) :=
            weight_mono hw fun i h => ⟨h.1, t, h.2⟩
          linarith
      _ = _ := by simp
  rw [weight_split w fails (fun i => ∃ t, score t i ≤ r), div_mul_eq_mul_div, le_div_iff₀ d]
  have g1 := mul_le_mul_of_nonneg_left good hr.1
  have g2 := mul_le_mul_of_nonneg_left bad (sub_nonneg.2 hr.2)
  linarith

/-- **Shopping when the rate of failures is known.** Of all candidates the weight `P` fails, and this is at most the share `r` of the total `n`. Then the released
ones that fail have at most the share `P / (P + n - P / r + (1 - r) P / (r T))` of the released weight. -/
public theorem shopping_le_rate {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (fails : Ω → Prop) {T : ℕ} (hT : 0 < T) (score : Fin T → Ω → ℝ)
    (cal : ∀ t, Calibrated w fails (fun _ => True) (score t)) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (few : weight w fails ≤ r * weight w fun _ => True) :
    weight w (fun i => fails i ∧ ∃ t, score t i ≤ r) *
        (weight w fails + weight w (fun _ => True) - weight w fails / r + (1 - r) * weight w fails / (r * T)) ≤
      weight w fails * weight w (fun i => ∃ t, score t i ≤ r) := by
  have T0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hr0 := hr.1
  set P := weight w fails
  set n := weight w fun _ => True
  set F := weight w (fun i => fails i ∧ ∃ t, score t i ≤ r)
  set G := weight w (fun i => ¬fails i ∧ ∃ t, score t i ≤ r)
  set U := weight w (fun i => ¬fails i ∧ ¬∃ t, score t i ≤ r)
  have FP : F ≤ P := weight_mono hw fun i h => h.1
  have F0 : 0 ≤ F := weight_nonneg hw _
  -- the good ones that no review rates low
  have parts : n = P + (G + U) := by
    have h1 := weight_split w fails fun _ => True
    have h2 := weight_split w (fun i => ∃ t, score t i ≤ r) fun i => ¬fails i
    simp only [and_true] at h1
    have c1 : (weight w fun i => (∃ t, score t i ≤ r) ∧ ¬fails i) = G := congrArg _ (funext fun i => propext and_comm)
    have c2 : (weight w fun i => (¬∃ t, score t i ≤ r) ∧ ¬fails i) = U := congrArg _ (funext fun i => propext and_comm)
    rw [h2, c1, c2] at h1
    exact h1
  have one (t : Fin T) : r * U ≤ (1 - r) * (P - weight w fun i => fails i ∧ score t i ≤ r) := by
    have hi := calibrated_ge hw (cal t) r
    simp only [true_and] at hi
    have s1 := weight_split w fails fun i => r < score t i
    have s2 := weight_split w (fun i => score t i ≤ r) fails
    have e : (fun i => ¬score t i ≤ r ∧ fails i) = fun i => fails i ∧ r < score t i := funext fun i => by simp only [not_le, and_comm]
    have e' : (fun i => score t i ≤ r ∧ fails i) = fun i => fails i ∧ score t i ≤ r := funext fun i => by simp only [and_comm]
    rw [e, e'] at s2
    have u : U ≤ weight w fun i => ¬fails i ∧ r < score t i := weight_mono hw fun i h => ⟨h.1, not_le.1 fun c => h.2 ⟨t, c⟩⟩
    have := mul_le_mul_of_nonneg_left u hr0.le
    have s3 : (weight w fun i => fails i ∧ r < score t i) = P - weight w fun i => fails i ∧ score t i ≤ r := by rw [eq_sub_iff_add_eq']; exact s2.symm
    rw [s1, s3] at hi
    nlinarith
  have cover : F ≤ ∑ t, weight w fun i => fails i ∧ score t i ≤ r := weight_exists_le hw fails score r
  have all : T * (r * U) ≤ (1 - r) * (T * P - F) := by
    calc T * (r * U) = ∑ _t : Fin T, r * U := by simp
      _ ≤ ∑ t, (1 - r) * (P - weight w fun i => fails i ∧ score t i ≤ r) := sum_le_sum fun t _ => one t
      _ = (1 - r) * (T * P - ∑ t, weight w fun i => fails i ∧ score t i ≤ r) := by rw [← mul_sum, sum_sub_distrib]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hr.2)
  have U1 : U ≤ (1 - r) * P / r - (1 - r) * F / (r * T) := by
    have : (1 - r) * P / r - (1 - r) * F / (r * T) = (1 - r) * (T * P - F) / (T * r) := by field_simp
    rw [this, le_div_iff₀ (by positivity)]; linarith
  rw [weight_split w fails fun i => ∃ t, score t i ≤ r]
  change F * _ ≤ P * (F + G)
  have k : 0 ≤ n - P / r := sub_nonneg.2 ((div_le_iff₀ hr0).2 (by linarith))
  have k2 := mul_le_mul_of_nonneg_right FP k
  have P0 : 0 ≤ P := weight_nonneg hw _
  have k3 := mul_le_mul_of_nonneg_left U1 P0
  have e1 : (1 - r) * P / r = P / r - P := by field_simp
  rw [e1] at k3
  have e2 : F * ((1 - r) * P / (r * T)) = P * ((1 - r) * F / (r * T)) := by ring
  have : G = n - P - U := by linarith
  rw [this]
  linarith

/-- **The bound is reached,** for each number of reviews and each limit `r`, by calibrated reviews of a population with positive weights in
which every candidate is released. -/
public theorem shopping_reached {T : ℕ} (hT : 0 < T) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (fails : Ω → Prop) (score : Fin T → Ω → ℝ), (∀ i, 0 < w i) ∧
      (∀ t i, score t i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ t, Calibrated w fails (fun _ => True) (score t)) ∧ (∀ i, ∃ t, score t i ≤ r) ∧
      0 < weight w (fun _ => True) ∧ weight w fails = r * T / (r * T + 1 - r) * weight w (fun _ => True) := by
  have T1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have d : 0 < r * T + 1 - r := by nlinarith [mul_nonneg hr.1.le (sub_nonneg.2 T1)]
  -- one good candidate, and for each review one that fails and that only this review rates low
  let w : Option (Fin T) → ℝ := fun i => i.elim (1 - r) fun _ => r
  let score : Fin T → Option (Fin T) → ℝ := fun t i => i.elim r fun j => if j = t then r else 1
  have all : weight w (fun _ => True) = r * T + 1 - r := by
    simp only [weight, if_true, Fintype.sum_option, w, Option.elim_none, Option.elim_some, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have bad : weight w (fun i => i ≠ none) = r * T := by
    simp only [weight, Fintype.sum_option, w, Option.elim_none, Option.elim_some, ne_eq, not_true_eq_false, if_false, reduceCtorEq,
      not_false_eq_true, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨Option (Fin T), inferInstance, w, fun i => i ≠ none, score, ?_, ?_, fun t v => ?_, ?_, all ▸ d, ?_⟩
  · rintro (_ | _); exacts [sub_pos.2 hr.2, hr.1]
  · rintro t (_ | j)
    · exact ⟨hr.1.le, hr.2.le⟩
    · change (if j = t then r else 1) ∈ _
      split_ifs; exacts [⟨hr.1.le, hr.2.le⟩, ⟨zero_le_one, le_rfl⟩]
  · simp only [weight, Fintype.sum_option, w, score, Option.elim_none, Option.elim_some, ne_eq, not_true_eq_false, false_and, if_false,
      reduceCtorEq, not_false_eq_true, true_and, zero_add]
    by_cases h : r = v
    · subst h
      have : ∀ j : Fin T, ((if j = t then r else 1) = r) ↔ j = t := fun j => by
        by_cases h : j = t <;> simp [h, hr.2.ne']
      simp [this]
    · by_cases h1 : v = 1
      · subst h1; simp [h]
      · have : ∀ j : Fin T, ¬((if j = t then r else 1) = v) := fun j => by
          split_ifs; exacts [h, fun e => h1 e.symm]
        simp [this, h]
  · rintro (_ | j)
    · exact ⟨⟨0, hT⟩, le_rfl⟩
    · exact ⟨j, by simp [score]⟩
  · rw [all, bad, div_mul_cancel₀ _ d.ne']

/-- With many reviews nearly all released candidates may fail. -/
public theorem shopping_tendsto {r : ℝ} (hr : 0 < r) : Tendsto (fun T : ℕ => r * T / (r * T + 1 - r)) atTop (𝓝 1) := by
  have h : Tendsto (fun T : ℕ => r * (T : ℝ) + (1 - r)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_inv_atTop_zero.comp h).const_mul (1 - r))
  simp only [mul_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [h.eventually_gt_atTop 0] with T hT
  have e : r * (T : ℝ) + 1 - r = r * T + (1 - r) := by ring
  rw [e, Function.comp_apply, eq_div_iff hT.ne', sub_mul, mul_assoc, inv_mul_cancel₀ hT.ne']; ring

/-- **One check repairs it.** Whatever the rule of release is, if the score that a release was based on is calibrated among the released
candidates and never above `r`, at most the share `r` of them fails. -/
public theorem release_check {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) {fails released : Ω → Prop} {quoted : Ω → ℝ}
    (cal : Calibrated w fails released quoted) {r : ℝ} (limit : ∀ i, released i → quoted i ≤ r) :
    weight w (fun i => fails i ∧ released i) ≤ r * weight w released := by
  have e : ∀ i, (released i ∧ quoted i ≤ r) = released i := fun i => propext ⟨fun h => h.1, fun h => ⟨h, limit i h⟩⟩
  simpa only [e] using calibrated_le hw cal r

end AISafetyAtlas.Oversight.ReviewShopping

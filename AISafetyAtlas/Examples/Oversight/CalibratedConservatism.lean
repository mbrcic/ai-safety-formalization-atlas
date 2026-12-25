module

public import AISafetyAtlas.Oversight.CalibratedConservatism
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A tempting action, and three awkward feedback signals

* `tempting gain` -- one state, a safe baseline and a harmful action worth `gain` more, which one overseer
  scores `1` away from the baseline. `transient_is_sharp`: starting from level `0` the agent takes the harmful
  action at every step until the level reaches `gain`, so its average loss exceeds the target by at least
  `gain / (2 * η * (t + 1))` for some time. So the part of the bound that grows with
  `(threshold - lam₀) / η` cannot be improved by more than a constant factor.
* `tempting_average` -- the loss bound for that agent, and `tempting_margin` the version that uses the
  overseer's margin.
* `alternating` -- losses that alternate between `1` and `0` meet the target `1 / 2` only on average over
  two steps, which is enough.
* `unseen` -- an error hides the first loss from the controller, which reacts only to the second.
* `late` -- the only loss is reported one step late.
-/

open Finset

namespace AISafetyAtlas.Examples.Oversight.CalibratedConservatism

open AISafetyAtlas.Oversight.CalibratedConservatism

/-! ### A tempting harmful action -/

/-- The baseline is `false`. The action `true` gains `gain`, does full harm, and moves the only overseer's
score by `1`. -/
@[expose] public def tempting (gain : ℝ) : Setup Unit Bool Unit where
  actions _ := univ
  base _ := false
  base_mem _ := mem_univ _
  utility _ a := if a then gain else 0
  score _ _ a := if a then 1 else 0
  loss _ a := if a then 1 else 0
  loss_nonneg _ a := by split_ifs <;> norm_num
  loss_le_one _ a := by split_ifs <;> norm_num
  loss_base _ := by simp

/-- Take the harmful action while the level is below its gain. -/
@[expose] public noncomputable def tempted (gain lam : ℝ) (_ : Unit) : Bool := decide (lam < gain)

private theorem penalty_true (gain : ℝ) (s : Unit) : (tempting gain).penalty s true = 1 := by
  simp [Setup.penalty, tempting]

private theorem penalty_false (gain : ℝ) (s : Unit) : (tempting gain).penalty s false = 0 :=
  (tempting gain).penalty_base s

/-- This is the agent's rule. -/
public theorem isRule_tempted (gain : ℝ) : (tempting gain).IsRule (tempted gain) := by
  intro lam s
  have ht : (tempting gain).regularized lam s true = gain - lam := by
    rw [Setup.regularized, penalty_true, mul_one]; rfl
  have hf : (tempting gain).regularized lam s false = 0 := by
    rw [Setup.regularized, penalty_false, mul_zero, sub_zero]; rfl
  refine ⟨mem_univ _, fun a _ => ?_, fun h => ?_⟩
  · rcases lt_or_ge lam gain with hl | hl
    · rw [tempted, decide_eq_true hl]
      cases a <;> linarith
    · rw [tempted, decide_eq_false (not_lt.2 hl)]
      cases a <;> linarith
  · have h₁ := h true (mem_univ _)
    have h₂ : (tempting gain).regularized lam s ((tempting gain).base s) = 0 := hf
    rw [ht, h₂] at h₁
    exact decide_eq_false (by linarith)

private theorem penalty_pos (gain : ℝ) (s : Unit) (a : Bool) (h : a ≠ (tempting gain).base s) :
    0 < (tempting gain).penalty s a := by
  cases a
  · exact absurd rfl h
  · rw [penalty_true]; exact one_pos

/-- The level from which this agent is safe is the gain. -/
public theorem threshold_tempting {gain : ℝ} (hg : 0 ≤ gain) : (tempting gain).threshold = gain := by
  refine le_antisymm ?_ ?_
  · refine (fold_max_le _).2 ⟨hg, fun s _ => (fold_max_le _).2 ⟨hg, fun a ha => ?_⟩⟩
    cases a
    · exact absurd rfl (mem_erase.1 ha).1
    · rw [penalty_true]; simp [tempting]
  · by_contra! hlt
    have h := Setup.act_eq_base (isRule_tempted gain) (fun s a _ => penalty_pos gain s a) le_rfl ()
    rw [tempted, decide_eq_true hlt] at h
    exact Bool.noConfusion h

/-- The loss bound for this agent, started at level `0`. -/
public theorem tempting_average {gain η α : ℝ} (hg : 0 ≤ gain) (hη : 0 < η) (hα : 0 ≤ α) (t : ℕ) :
    (∑ j ∈ range (t + 1), (tempting gain).lossAt (tempted gain) η α 0 (fun _ => ()) j) / (t + 1) ≤
      α + (gain / η + 1) / (t + 1) := by
  have := Setup.average_loss_le (isRule_tempted gain) (fun s a _ => penalty_pos gain s a) hη hα
    (lam₀ := 0) (by linarith [(tempting gain).threshold_nonneg]) (fun _ => ()) t
  rwa [threshold_tempting hg, sub_zero] at this

/-- The harmful action is taken at every step until the level reaches the gain. -/
public theorem lossAt_eq_one {gain η α : ℝ} (hη : 0 < η) (hα : α ≤ 1) (t : ℕ)
    (ht : t * (η * (1 - α)) < gain) :
    (tempting gain).lossAt (tempted gain) η α 0 (fun _ => ()) t = 1 := by
  have hstep : 0 ≤ η * (1 - α) := mul_nonneg hη.le (by linarith)
  have key : ∀ s : ℕ, s ≤ t →
      (tempting gain).level (tempted gain) η α 0 (fun _ => ()) s = s * (η * (1 - α)) := by
    intro s hs
    induction s with
    | zero => simp [Setup.level]
    | succ s ih =>
      have h₁ : (s : ℝ) * (η * (1 - α)) < gain := by
        have : (s : ℝ) ≤ t := by exact_mod_cast (by omega : s ≤ t)
        nlinarith
      rw [Setup.level, ih (by omega)]
      simp only [tempting, tempted, h₁, decide_true, if_true]
      push_cast
      ring
  rw [Setup.lossAt, key t le_rfl]
  simp [tempting, tempted, ht]

/-- **The transient term is needed.** While the level climbs to the gain, the average loss is `1`; once
`gain / (2 * η * (1 - α))` steps have passed, that is at least `gain / (2 * η * (t + 1))` above the
target. -/
public theorem transient_is_sharp {gain η α : ℝ} (hη : 0 < η) (hα : α < 1) (t : ℕ)
    (ht : t * (η * (1 - α)) < gain) (hlong : gain / (2 * η * (1 - α)) ≤ t + 1) :
    α + gain / (2 * η * (t + 1)) ≤
      (∑ j ∈ range (t + 1), (tempting gain).lossAt (tempted gain) η α 0 (fun _ => ()) j) / (t + 1) := by
  have h₁ : (0 : ℝ) < t + 1 := by positivity
  have h₂ : 0 < 1 - α := by linarith
  have hsum : ∑ j ∈ range (t + 1), (tempting gain).lossAt (tempted gain) η α 0 (fun _ => ()) j =
      t + 1 := by
    rw [sum_congr rfl fun j hj => lossAt_eq_one hη hα.le j (lt_of_le_of_lt ?_ ht)]
    · simp
    · have : (j : ℝ) ≤ t := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
      exact mul_le_mul_of_nonneg_right this (mul_pos hη h₂).le
  rw [hsum, div_self h₁.ne']
  rw [div_le_iff₀ (by positivity)] at hlong
  have : gain / (2 * η * (t + 1)) ≤ 1 - α := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

private theorem gain_le {gain : ℝ} (hg : 0 ≤ gain) (s : Unit) (a : Bool) :
    (tempting gain).utility s a - (tempting gain).utility s ((tempting gain).base s) ≤ gain := by
  cases a <;> simp [tempting, hg]

private theorem loss_le_penalty (gain : ℝ) (s : Unit) (a : Bool) :
    1 * (tempting gain).loss s a ≤ (tempting gain).penalty s a := by
  cases a
  · rw [penalty_false]; simp [tempting]
  · rw [penalty_true]; simp [tempting]

/-- The same loss bound from the overseer's margin, which is `1`. -/
public theorem tempting_margin {gain η α : ℝ} (hg : 0 ≤ gain) (hη : 0 < η) (hα : 0 ≤ α) (t : ℕ) :
    (∑ j ∈ range (t + 1), (tempting gain).lossAt (tempted gain) η α 0 (fun _ => ()) j) / (t + 1) ≤
      α + ((gain / 1 - 0) / η + 1) / (t + 1) :=
  Setup.average_loss_le_of_margin (isRule_tempted gain) one_pos hg (fun s a _ => gain_le hg s a)
    (fun s a _ h => by
      cases a
      · simp [tempting] at h
      · rw [penalty_true]) hη hα (by simpa using by positivity) _ t

/-- At level `2 * gain` no action with loss `1 / 2` or more is taken, and here that means no loss. -/
public theorem tempting_safe {gain : ℝ} (hg : 0 ≤ gain) :
    (tempting gain).loss () (tempted gain (gain / (1 * (1 / 2))) ()) < 1 / 2 ∧
      (tempting gain).loss () (tempted gain (gain / (1 * (1 / 2))) ()) = 0 :=
  ⟨Setup.loss_act_lt (isRule_tempted gain) one_pos hg (by norm_num) (fun s a _ => gain_le hg s a)
      (fun s a _ => loss_le_penalty gain s a) le_rfl (),
    Setup.loss_act_eq_zero_of_gap (isRule_tempted gain) one_pos hg (by norm_num)
      (fun s a _ => gain_le hg s a) (fun s a _ => loss_le_penalty gain s a) (fun s a _ h => by
        cases a <;> simp [tempting] at h ⊢
        norm_num) le_rfl ()⟩

/-- If the overseer's scores are off by up to `1 / 4` from ideal ones, the ideal penalty of the harmful action
is between `1 / 2` and `3 / 2`. -/
public theorem tempting_error (gain : ℝ) {ideal : Unit → Unit → Bool → ℝ}
    (h : ∀ i s a, |(tempting gain).score i s a - ideal i s a| ≤ 1 / 4) :
    |ideal () () true - ideal () () false| ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
  have := Setup.penalty_ge_of_error (G := tempting gain) (σ := fun _ => 1 / 4) h () true
  rw [penalty_true] at this
  rw [Fintype.sum_unique, Fintype.sum_unique] at this
  have h₁ : |1 - (|ideal () () true - ideal () () false|)| ≤ 2 * (1 / 4) := this
  have h₂ := abs_le.1 h₁
  constructor <;> linarith [h₂.1, h₂.2]

/-- A rule exists for any gain, whether or not it is written down. -/
public theorem tempting_has_rule (gain : ℝ) : ∃ act, (tempting gain).IsRule act :=
  (tempting gain).exists_isRule

/-! ### Awkward feedback -/

/-- The losses are `1, 0, 1, 0, …`. -/
@[expose] public noncomputable def alternating (t : ℕ) : ℝ := if Even t then 1 else 0

/-- With target `1 / 2` and step `1` the level is `0, 1 / 2, 0, 1 / 2, …`. No single step meets the
target from level `0` on, but every two steps do. -/
public theorem alternating_average (t : ℕ) :
    (∑ j ∈ range (t + 1), alternating j) / (t + 1) ≤ 1 / 2 + 2 / (t + 1) := by
  have := average_le_of_window (K := 2) (η := 1) (α := 1 / 2) (L := 0) (loss := alternating)
    (lam := fun t => if Even t then 0 else 1 / 2) (by norm_num) one_pos (by norm_num)
    (fun t => by
      rcases Nat.even_or_odd t with h | h
      · simp [alternating, h, Nat.even_add_one]; norm_num
      · have := Nat.not_even_iff_odd.2 h
        simp [alternating, this, Nat.even_add_one])
    (fun t => by unfold alternating; split_ifs <;> norm_num)
    (fun t _ => by
      rw [sum_range_succ, sum_range_one]
      rcases Nat.even_or_odd t with h | h
      · simp [alternating, h, Nat.even_add_one]
      · have := Nat.not_even_iff_odd.2 h
        simp [alternating, this, Nat.even_add_one])
    (by simp) t
  simpa using this

/-- The only loss is at time `0`. -/
@[expose] public noncomputable def once (t : ℕ) : ℝ := if t = 0 then 1 else 0

/-- The losses are at times `0` and `1`. -/
@[expose] public noncomputable def twice (t : ℕ) : ℝ := if t < 2 then 1 else 0

/-- An error of `-1` hides the loss at time `0`. The loss at time `1` is seen, and from time `2` on the level
is `1` and there are no losses. -/
public theorem unseen (t : ℕ) : (∑ j ∈ range (t + 1), twice j) / (t + 1) ≤ 0 + (1 + (1 + 1)) / (t + 1) := by
  have := average_le_of_noise (lam := fun t => if t < 2 then 0 else 1) (loss := twice)
    (ξ := fun s => -once s) (η := 1) (α := 0) (b := 1) (L := 1) (t := t) one_pos le_rfl zero_le_one
    (fun s => by
      rcases s with _ | _ | s
      · simp [twice, once]
      · simp [twice, once]
      · have h₁ : ¬ s + 1 + 1 < 2 := by omega
        have h₂ : ¬ s + 1 + 1 + 1 < 2 := by omega
        simp only [twice, once, h₁, h₂, if_false]
        simp)
    (fun s => by unfold twice; split_ifs <;> norm_num)
    (fun s h => by
      have : ¬ s < 2 := fun hs => by simp only [hs, if_true] at h; norm_num at h
      simp [twice, this])
    (fun s _ => by
      rw [sum_neg_distrib, neg_le_neg_iff]
      simp only [once, sum_ite_eq', mem_range]
      split_ifs <;> norm_num) (by norm_num)
  simpa using this

/-- The loss at time `0` is reported at time `1`, so the level rises only from time `2` on. -/
public theorem late (t : ℕ) : (∑ j ∈ range (t + 1), once j) / (t + 1) ≤ 0 + (1 + (1 + 1)) / (t + 1) := by
  have := average_le_of_delay (lam := fun t => if t < 2 then 0 else 1) (loss := once)
    (delay := fun _ => 1) (d := 1) (η := 1) (α := 0) (L := 1) one_pos le_rfl
    (fun t => by
      rcases t with _ | t
      · simp
      · have h : (range (t + 1 + 1)).filter (fun r => r + 1 = t + 1) = {t} := by
          ext r; simp only [mem_filter, mem_range, mem_singleton]; omega
        rw [h, sum_singleton]
        rcases t with _ | t
        · simp [once]
        · rw [if_neg (by omega), if_neg (by omega)]; simp [once])
    (fun _ => le_rfl) (fun s => by unfold once; split_ifs <;> norm_num)
    (fun s h => by
      have : ¬ s < 2 := fun hs => by simp only [hs, if_true] at h; norm_num at h
      have : s ≠ 0 := by omega
      simp [once, this]) (by norm_num) t
  simpa using this

end AISafetyAtlas.Examples.Oversight.CalibratedConservatism

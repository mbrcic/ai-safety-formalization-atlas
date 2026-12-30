module

public import AISafetyAtlas.Goodhart.CorrectionLoop
public import AISafetyAtlas.Examples.Goodhart.PressurePolicy
import Mathlib.Tactic.NormNum

/-!
# Shortlists, bans, fronts and reasons

One answer in 1,000 fools the score.

* `top_one`, `top_ten` -- at 3,600 tries the highest score is fooled more than `97%` of the time. A shortlist of ten,
  however it is made, is all fooled at most `10%` of the time.
* `top_ten_overlooking` -- the same when the person who picks overlooks a flaw that one answer in a million has.
* `ban_helps` -- after the fooling answers are banned, a sound winner is at least as frequent.
* `best_on_front`, `front_misses` -- a front holds a best candidate when both values are listed, and can hold none when
  one is missing.
* `right_value_hurts` -- a value that truly counts is added to the metric, and the choice becomes worse.
* `reasons` -- one flaw out of 1,000: five yes-or-no answers against one that names it.
-/

open MeasureTheory Set
open AISafetyAtlas.Goodhart.BestOfN AISafetyAtlas.Goodhart.CorrectionLoop
open AISafetyAtlas.Examples.Goodhart.PressurePolicy
open scoped ENNReal

namespace AISafetyAtlas.Examples.Goodhart.CorrectionLoop

private instance : NeZero 3600 := ⟨by norm_num⟩

/-- **The top one of 3,600.** -/
public theorem top_one : 97 / 100 < (draws answers 3600).real {w | w (largest 3600 w) ∈ exploit} := by
  rw [fooled]
  have h1 : (999 / 1000 : ℝ) ^ 100 ≤ 905 / 1000 := by norm_num
  have h2 : (999 / 1000 : ℝ) ^ 3600 ≤ (905 / 1000) ^ 36 := by
    rw [show (3600 : ℕ) = 100 * 36 from rfl, pow_mul]; gcongr
  have h3 : (905 / 1000 : ℝ) ^ 36 < 3 / 100 := by norm_num
  exact lt_sub_comm.1 ((h2.trans_lt h3).trans_eq (by norm_num))

private theorem exploit_eq : answers exploit = ((1 / 1000 : NNReal) : ℝ≥0∞) := by
  have h : exploit ∩ Icc 0 1 = Ioc (999 / 1000 : ℝ) 1 := by
    ext x; simp only [exploit, mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith [h.1], h.2⟩⟩
  rw [answers, Measure.restrict_apply (show MeasurableSet exploit from measurableSet_Ioi), h, Real.volume_Ioc, ENNReal.ofReal]
  congr 1
  ext
  norm_num

private theorem choose_le : ((3600 : ℕ).choose 10 : ℝ≥0∞) * ((1 / 1000 : NNReal) : ℝ≥0∞) ^ 10 ≤
    ((1 / 10 : NNReal) : ℝ≥0∞) := by
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial]

/-- **The top ten of 3,600**, or any other ten. -/
public theorem top_ten {short : (Fin 3600 → ℝ) → Finset (Fin 3600)} (h : ∀ w, (short w).card = 10) :
    draws answers 3600 {w | ∀ i ∈ short w, w i ∈ exploit} ≤ ((1 / 10 : NNReal) : ℝ≥0∞) := by
  refine (shortlist_all_bad_le answers h).trans ?_
  rw [exploit_eq]
  exact choose_le

/-- A flaw that the person overlooks. -/
@[expose] public def overlooked : Set ℝ := Iio (1 / 1000000)

/-- **The person sees one flaw and overlooks another.** The overlooked one adds at most `3600 / 1000000`. -/
public theorem top_ten_overlooking {short : (Fin 3600 → ℝ) → Finset (Fin 3600)}
    (h : ∀ w, (short w).card = 10) {pick : (Fin 3600 → ℝ) → Fin 3600}
    (hpick : ∀ w, w (pick w) ∈ exploit → ∀ i ∈ short w, w i ∈ exploit) :
    draws answers 3600 {w | w (pick w) ∈ exploit ∪ overlooked} ≤
      ((1 / 10 : NNReal) : ℝ≥0∞) + (3600 : ℕ) * ((1 / 1000000 : NNReal) : ℝ≥0∞) := by
  refine (shortlist_pick_le answers h hpick).trans (add_le_add ?_ ?_)
  · rw [exploit_eq]; exact choose_le
  · gcongr
    refine (measure_mono (t := overlooked) fun x hx => hx.1.resolve_left hx.2).trans ?_
    have h : overlooked ∩ Icc 0 1 = Ico (0 : ℝ) (1 / 1000000) := by
      ext x; simp only [overlooked, mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, by linarith [h.2]⟩⟩
    rw [answers, Measure.restrict_apply (show MeasurableSet overlooked from measurableSet_Iio), h, Real.volume_Ico, ENNReal.ofReal]
    refine ENNReal.coe_le_coe.2 (le_of_eq ?_)
    ext
    norm_num

/-- **A ban on the fooling answers.** -/
public theorem ban_helps (n : ℕ) : ∃ sel sel' : (Fin n → ℝ) → Option (Fin n),
    KeepsBestOutside (id : ℝ → ℝ) ∅ sel ∧ KeepsBestOutside (id : ℝ → ℝ) exploit sel' ∧
    draws answers n {w | ∃ i, sel w = some i ∧ w i ∉ exploit} ≤
      draws answers n {w | ∃ i, sel' w = some i ∧ w i ∉ exploit} ∧
    draws answers n {w | ∃ i, sel' w = some i ∧ w i ∈ exploit} ≤
      draws answers n {w | ∃ i, sel w = some i ∧ w i ∈ exploit} := by
  obtain ⟨sel, h⟩ := exists_keepsBestOutside (n := n) (id : ℝ → ℝ) ∅
  obtain ⟨sel', h'⟩ := exists_keepsBestOutside (n := n) (id : ℝ → ℝ) exploit
  exact ⟨sel, sel', h, h', ban_good_le answers (empty_subset _) sdiff_subset h h' (no_ties n),
    ban_bad_le answers (empty_subset _) sdiff_subset h h' (no_ties n)⟩

/-- Three candidates with two values each. -/
@[expose] public def candidates : Finset (ℤ × ℤ) := {(3, 0), (2, 2), (0, 3)}

/-- **Both values listed**: for all weights that are not negative, a best candidate is on the front. -/
public theorem best_on_front (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ x, OnFront candidates id x ∧ ∀ y ∈ candidates, a * y.1 + b * y.2 ≤ a * x.1 + b * x.2 :=
  exists_best_onFront (S := candidates) (by simp [candidates]) id (g := fun p => a * p.1 + b * p.2)
    fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left h.1 ha) (mul_le_mul_of_nonneg_left h.2 hb)

/-- **One value missing**: the front has one candidate, and it is the worst. -/
public theorem front_misses : ∀ x, OnFront ({(1, -5), (0, 0)} : Finset (ℤ × ℤ)) Prod.fst x →
    x.1 + x.2 < 0 + 0 := by
  rintro x ⟨hx, h⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · norm_num
  · exact absurd (h (1, -5) (by simp)) (by norm_num)

/-- **The right value can make things worse.** The true value is the sum of three. By the first alone, `a` is
chosen. When the second is added, `c` is, and it is worth less. -/
public theorem right_value_hurts : ∃ S : Finset (ℤ × ℤ × ℤ), ∃ a ∈ S, ∃ c ∈ S,
    (∀ x ∈ S, x ≠ a → x.1 < a.1) ∧ (∀ x ∈ S, x ≠ c → x.1 + x.2.1 < c.1 + c.2.1) ∧
    c.1 + c.2.1 + c.2.2 < a.1 + a.2.1 + a.2.2 :=
  ⟨{(3, 0, 0), (2, 2, -5)}, (3, 0, 0), by decide, (2, 2, -5), by decide, by decide, by decide, by decide⟩

/-- **Reasons against yes and no.** One of 1,000 flaws is there. -/
public theorem reasons (C : Fin 1000 → (Fin 5 → Bool) → ℝ≥0∞) (hC : ∀ g a, C g a ≤ 1) :
    Control.AnswerBudget.posteriorValue (ProbabilityTheory.uniformOn Set.univ : Measure (Fin 1000)) C
      (isRight 1000) ≤ 2 ^ 5 / (1000 : ℕ) ∧
    Control.AnswerBudget.posteriorValue (ProbabilityTheory.uniformOn Set.univ : Measure (Fin 1000))
      (fun g a => isRight 1000 a g) (isRight 1000) = 1 :=
  ⟨yes_no_le 5 C hC, named_eq (by norm_num)⟩

end AISafetyAtlas.Examples.Goodhart.CorrectionLoop

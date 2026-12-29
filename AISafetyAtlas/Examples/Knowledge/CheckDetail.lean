module

public import AISafetyAtlas.Knowledge.CheckDetail
public import AISafetyAtlas.Examples.Knowledge.SpotChecks

/-!
# Checks that show an answer, and checks that say yes or no

A million possible answers look the same in the usual view. One look in a hundred brings a check. If a check shows the answer,
`299` looks are enough to be right `95` percent of the time (`SpotChecks.one_percent_reached`).

* `yes_or_no` -- if a check says only yes or no, then after `1383` looks an answer is right less than `95` percent of the
  time on average, whatever is asked and however it is chosen.
* `sure_and_coin_mass`, `name_the_coin` -- the measure for two situations, and a rule that reaches it.
-/

namespace AISafetyAtlas.Examples.Knowledge.CheckDetail

open AISafetyAtlas.Knowledge.CheckDetail AISafetyAtlas.Knowledge.SpotChecks AISafetyAtlas.Decision
open AISafetyAtlas.Learning.Decoys AISafetyAtlas.Control.AnswerBudget
open scoped ENNReal

variable {Q : Type*}

private theorem small : (1.01 : ℝ) ^ 1383 < 950000 := by
  have h : (1.01 : ℝ) ^ 1383 = (((1.01 ^ 10) ^ 2) ^ 23) ^ 3 * 1.01 ^ 3 := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  have h1 : (1.01 : ℝ) ^ 10 < 1.104623 := by norm_num
  have h2 : ((1.01 : ℝ) ^ 10) ^ 2 < 1.220192 := (pow_lt_pow_left₀ h1 (by positivity) two_ne_zero).trans (by norm_num)
  have h3 : (((1.01 : ℝ) ^ 10) ^ 2) ^ 23 < 97.25 := (pow_lt_pow_left₀ h2 (by positivity) (by norm_num)).trans (by norm_num)
  have h4 : ((((1.01 : ℝ) ^ 10) ^ 2) ^ 23) ^ 3 < 919800 := (pow_lt_pow_left₀ h3 (by positivity) (by norm_num)).trans (by norm_num)
  rw [h]
  calc _ ≤ 919800 * (1.01 : ℝ) ^ 3 := by gcongr
    _ < _ := by norm_num

private theorem yes_or_no_aux {Y : Type*} [Fintype Y] [Nonempty Y] (q : PMF Bool) (h0 : q false = ENNReal.ofReal 0.99)
    (h1 : q true = ENNReal.ofReal 0.01) (check : Y → Q → PMF Bool) (next : List (Unit × Option Bool) → PMF Q)
    (guess : List (Unit × Option Bool) → PMF Y) (n : ℕ) (hn : (1.01 : ℝ) ^ n < 950000) :
    ∑ x, ((looks next (audited q (fun _ _ => PMF.pure ()) check) x n).bind guess).toOuterMeasure {x}
      < ENNReal.ofReal 950000 := by
  refine (few_outcomes q (fun _ _ => PMF.pure ()) check next id (fun _ _ _ => rfl) (fun x => {x}) (r := 1)
    (fun y => ?_) guess n).trans_lt ?_
  · refine (Set.ncard_le_one_iff).2 fun {i j} hi hj => ?_
    exact (Set.mem_singleton_iff.1 hi).symm.trans (Set.mem_singleton_iff.1 hj)
  · have e : q false + q true * Fintype.card Bool = ENNReal.ofReal 1.01 := by
      rw [h0, h1, Fintype.card_bool, Nat.cast_ofNat, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [e, Nat.cast_one, one_mul, ← ENNReal.ofReal_pow (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hn

/-- **Yes or no is far less.** After `1383` looks the chances of a right answer add up to less than `950000`. So for a million
possible answers the average chance is still below `0.95`, whatever is asked. -/
public theorem yes_or_no {Y : Type*} [Fintype Y] [Nonempty Y] (q : PMF Bool) (h0 : q false = ENNReal.ofReal 0.99)
    (h1 : q true = ENNReal.ofReal 0.01) (check : Y → Q → PMF Bool) (next : List (Unit × Option Bool) → PMF Q)
    (guess : List (Unit × Option Bool) → PMF Y) :
    ∑ x, ((looks next (audited q (fun _ _ => PMF.pure ()) check) x 1383).bind guess).toOuterMeasure {x}
      < ENNReal.ofReal 950000 :=
  yes_or_no_aux q h0 h1 check next guess 1383 small

/-- A sure thing and a coin with the chance `q` of the other side: `1 + q`. -/
public theorem sure_and_coin_mass (q : PMF Bool) :
    (columnMass fun (b : Bool) x => (cond b (PMF.pure true) q) x) + q true = 2 := by
  rw [← SpotChecks.sure_and_coin q, sharedAll_pair]
  exact columnMass_add_shared _ _

/-- Some rule that names the situation reaches the measure. -/
public theorem name_the_coin (q : PMF Bool) : ∃ rule : Bool → Bool,
    ∑ b, ((cond b (PMF.pure true) q).map rule).toOuterMeasure {b} + q true = 2 := by
  obtain ⟨rule, h⟩ := exists_sum_right_eq fun b : Bool => cond b (PMF.pure true) q
  exact ⟨rule, by rw [h]; exact sure_and_coin_mass q⟩

end AISafetyAtlas.Examples.Knowledge.CheckDetail

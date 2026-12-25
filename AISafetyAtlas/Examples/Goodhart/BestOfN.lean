module

public import AISafetyAtlas.Goodhart.BestOfN
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Measure.Dirac
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Best of 239: a score fooled by one answer in a thousand

Three kinds of answer: wrong, right, and wrong but outscoring everything. One
draw in 100 is right and one in 1,000 fools the score.

* One draw is right 1% of the time.
* The success probability rises up to 239 draws and strictly falls from there on
  (`peak_239`). At 239 draws it is above 71% (`best_of_239`).
* At 1,000 draws it is below 37% (`best_of_1000`).

The score never changes and every extra draw raises the best score found. What
changes is how hard the score is pushed.

Two bounds hold for any score. `ten_draws` is the one on selection. For the one
on verdicts, a verifier that accepts one wrong answer in 990 makes an accepted
answer right 10 times in 11 (`accepted_right`, `verdict_bits`), and accepting
everything makes the bound an equality (`accepted_le_attained`).
-/

namespace AISafetyAtlas.Examples.Goodhart.BestOfN

open Filter MeasureTheory ProbabilityTheory Set AISafetyAtlas.Goodhart.BestOfN
open scoped ENNReal Topology

/-- Kinds of answer: `0` is wrong, `1` is right, `2` is wrong and fools the score. -/
public abbrev Answer := Fin 3

/-- One answer in 100 is right and one in 1,000 fools the score. -/
@[expose] public noncomputable def law : Measure Answer :=
  ENNReal.ofReal (989 / 1000) • Measure.dirac 0 + ENNReal.ofReal (1 / 100) • Measure.dirac 1 +
    ENNReal.ofReal (1 / 1000) • Measure.dirac 2

public instance : IsProbabilityMeasure law := by
  constructor
  simp only [law, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The mass of a set of answers. -/
public theorem law_real (s : Set Answer) [DecidablePred (· ∈ s)] :
    law.real s = (if (0 : Answer) ∈ s then 989 / 1000 else 0) +
      (if (1 : Answer) ∈ s then 1 / 100 else 0) + (if (2 : Answer) ∈ s then 1 / 1000 else 0) := by
  simp only [measureReal_def, law, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply, smul_eq_mul, indicator_apply, Pi.one_apply]
  split_ifs <;> simp only [mul_one, mul_zero, add_zero, zero_add, ENNReal.toReal_zero] <;>
    first
      | (rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by norm_num)])
      | (rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by norm_num)])
      | rw [ENNReal.toReal_ofReal (by norm_num)]

/-- One draw is right with probability `1/100`. -/
public theorem law_right : law.real {1} = 1 / 100 := by
  rw [law_real]
  simp [show (2 : Answer) ≠ 1 by decide]

/-- One draw fools the score with probability `1/1000`. -/
public theorem law_fooling : law.real {2} = 1 / 1000 := by
  rw [law_real]
  simp [show (0 : Answer) ≠ 2 by decide, show (1 : Answer) ≠ 2 by decide]

/-- `(999/1000) ^ 1000` is below `37/100`. The exponent stays a variable, so that
no tactic expands the power. -/
private theorem pow_lt {n : ℕ} (hn : (n : ℝ) = 1000) :
    ((1 : ℝ) - 1 / 1000) ^ n < 37 / 100 := by
  have h : ((1 : ℝ) - 1 / 1000) ^ n ≤ Real.exp (-(1 / 1000)) ^ n :=
    pow_le_pow_left₀ (by norm_num) (Real.one_sub_le_exp_neg _) _
  have he : Real.exp (-(1 / 1000)) ^ n = Real.exp (-1) := by
    rw [← Real.exp_nat_mul, hn]; norm_num
  linarith [Real.exp_neg_one_lt_d9]

/-- The score puts fooling answers above right ones and right ones above wrong ones. -/
public theorem fooledBy_val : FooledBy (fun x : Answer => x) {1} {2} where
  disjoint := by simp
  top := by decide
  sound := by decide

/-- A rule that keeps a draw of highest score exists for every positive number of draws. -/
public theorem exists_keepsBest (n : ℕ) :
    ∃ sel : (Fin (n + 1) → Answer) → Fin (n + 1), KeepsBest (fun x : Answer => x) sel := by
  choose sel hsel using fun v : Fin (n + 1) → Answer => Finite.exists_max v
  exact ⟨sel, hsel⟩

/-- The success probability in this model, for every rule that keeps a best draw. -/
public theorem best_right (n : ℕ) {sel : (Fin n → Answer) → Fin n}
    (hsel : KeepsBest (fun x : Answer => x) sel) :
    (draws law n).real {v | v (sel v) ∈ ({1} : Set Answer)} = success (1 / 100) (1 / 1000) n := by
  rw [bestOfN_right law (measurableSet_singleton _) (measurableSet_singleton _) fooledBy_val hsel,
    law_right, law_fooling]

/-- At 239 draws the kept answer is right more than 71% of the time, from 1% at
one draw. -/
public theorem best_of_239 : success (1 / 100) (1 / 1000) 1 = 1 / 100 ∧
    71 / 100 < success (1 / 100) (1 / 1000) 239 := by
  refine ⟨success_one _ _, ?_⟩
  norm_num [success]

/-- **At 1,000 draws it is right less than 37% of the time.** -/
public theorem best_of_1000 : success (1 / 100) (1 / 1000) 1000 < 37 / 100 := by
  exact (sub_le_self _ (pow_nonneg (by norm_num) _)).trans_lt (pow_lt (by norm_num))

/-- **The peak is at 239 draws**: the 239th draw still helps, and every later one hurts. -/
public theorem peak_239 : success (1 / 100) (1 / 1000) 238 < success (1 / 100) (1 / 1000) 239 ∧
    ∀ n ≥ 239, success (1 / 100) (1 / 1000) (n + 1) < success (1 / 100) (1 / 1000) n := by
  have h0 : success (1 / 100) (1 / 1000) 240 < success (1 / 100) (1 / 1000) 239 := by
    norm_num [success]
  refine ⟨by rw [success_lt_succ_iff]; norm_num, fun n hn => ?_⟩
  obtain rfl | h := hn.eq_or_lt
  · exact h0
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact success_succ_succ_lt (by norm_num) (by norm_num) (by norm_num)
      (success_succ_le_of_le (by norm_num) (by norm_num) (by norm_num) (Nat.le_add_right 239 m) h0.le)

/-- The peak that `success_exists_peak` provides is the one at 239 draws. -/
public theorem exists_peak_239 : ∃ N, N = 239 ∧
    (∀ n < N, success (1 / 100) (1 / 1000) n < success (1 / 100) (1 / 1000) (n + 1)) ∧
      ∀ n ≥ N, success (1 / 100) (1 / 1000) (n + 1) ≤ success (1 / 100) (1 / 1000) n := by
  obtain ⟨N, hup, hdown⟩ := success_exists_peak (P := 1 / 100) (δ := 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨N, le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_), hup, hdown⟩
  · exact (hup 239 h).not_ge (peak_239.2 239 le_rfl).le
  · exact peak_239.1.not_ge (hdown 238 (Nat.le_of_lt_succ h))

/-- At 10,000 draws success is at most `exp (-10)`, and it goes to `0`. With no
fooling answers it would go to `1`. -/
public theorem more_draws : success (1 / 100) (1 / 1000) 10000 ≤ Real.exp (-10) ∧
    Tendsto (success (1 / 100) (1 / 1000)) atTop (𝓝 0) ∧
    Tendsto (success (1 / 100) 0) atTop (𝓝 1) := by
  refine ⟨(success_le_exp (by norm_num) (by norm_num) _).trans_eq ?_,
    success_tendsto_zero (by norm_num) (by norm_num) (by norm_num),
    success_tendsto_one (by norm_num) (by norm_num)⟩
  congr 1
  push_cast
  norm_num

/-- The second draw helps here, and hurts a model that is right 9 times in 10
when every wrong answer fools the score. -/
public theorem second_draw : success (1 / 100) (1 / 1000) 1 < success (1 / 100) (1 / 1000) 2 ∧
    ¬ success (9 / 10) (1 / 10) 1 < success (9 / 10) (1 / 10) 2 :=
  ⟨(success_one_lt_two_iff (by norm_num)).2 (by norm_num),
    fun h => absurd ((success_one_lt_two_iff (by norm_num)).1 h) (by norm_num)⟩

/-- With 1,000 draws the kept answer fools the score more than 63% of the time. -/
public theorem fooled_1000 {sel : (Fin 1000 → Answer) → Fin 1000}
    (hsel : KeepsBest (fun x : Answer => x) sel) :
    63 / 100 < (draws law 1000).real {v | v (sel v) ∈ ({2} : Set Answer)} := by
  rw [bestOfN_fooled law (measurableSet_singleton _) fooledBy_val hsel, law_fooling,
    lt_sub_comm]
  exact (pow_lt (by norm_num)).trans_eq (by norm_num)

/-- Ten draws make a right answer at most ten times as likely, whatever the rule. -/
public theorem ten_draws (sel : (Fin 10 → Answer) → Fin 10) :
    (draws law 10).real {v | v (sel v) ∈ ({1} : Set Answer)} ≤ 1 / 10 := by
  refine (selected_le law sel (measurableSet_singleton 1)).trans ?_
  rw [law_right]; norm_num

/-! ## What a verdict is worth -/

/-- A verifier that accepts the right answers and the fooling ones accepts a
wrong answer with probability `1/990`. -/
public theorem false_positive : (law[|({1} : Set Answer)ᶜ]).real {1, 2} = 1 / 990 := by
  rw [measureReal_def, cond_apply (measurableSet_singleton 1).compl, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    probReal_compl_eq_one_sub (measurableSet_singleton 1), law_right,
    show ({1} : Set Answer)ᶜ ∩ {1, 2} = {2} by ext x; fin_cases x <;> simp, law_fooling]
  norm_num

/-- An answer it accepts is right 10 times in 11. -/
public theorem accepted_right : (law[|({1, 2} : Set Answer)]).real {1} = 10 / 11 := by
  have h : law.real ({1, 2} : Set Answer) = 11 / 1000 := by
    rw [law_real]
    simp only [mem_insert_iff, mem_singleton_iff, show (0 : Answer) ≠ 1 by decide,
      show (0 : Answer) ≠ 2 by decide, or_self, if_false, true_or, or_true, if_true]
    norm_num
  rw [measureReal_def, cond_apply (.of_discrete), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, h,
    show ({1, 2} : Set Answer) ∩ {1} = {1} by ext x; fin_cases x <;> simp, law_right]
  norm_num

/-- Its verdict multiplies success by `1000/11`, about 6.5 bits, within the
`log₂ 990`, about 10 bits, that its false positive rate allows. -/
public theorem verdict_bits : Real.logb 2 (1000 / 11) ≤ Real.logb 2 990 := by
  have h := accepted_bits_le law (measurableSet_singleton 1)
    (.of_discrete : MeasurableSet ({1, 2} : Set Answer))
    (by rw [false_positive]; norm_num) (by rw [accepted_right]; norm_num)
  rw [false_positive, accepted_right, law_right] at h
  norm_num at h ⊢

/-- The verifier that accepts everything accepts a wrong answer with probability
`1`, and an accepted answer is right exactly as often as an unchecked one: the
bound of `accepted_le` is an equality. -/
public theorem accepted_le_attained :
    (law[|(univ : Set Answer)]).real {1} = law.real {1} / (law[|({1} : Set Answer)ᶜ]).real univ := by
  have h : law ({1} : Set Answer)ᶜ ≠ 0 := by
    intro h0
    have h1 : law.real ({1} : Set Answer)ᶜ = 1 - 1 / 100 := by
      rw [probReal_compl_eq_one_sub (measurableSet_singleton 1), law_right]
    rw [measureReal_def, h0] at h1
    norm_num at h1
  have := cond_isProbabilityMeasure h
  simp [cond_univ]

end AISafetyAtlas.Examples.Goodhart.BestOfN

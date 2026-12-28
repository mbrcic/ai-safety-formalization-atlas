module

public import AISafetyAtlas.Goodhart.PressurePolicy
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum

/-!
# Climbing safely, and choosing the number of tries by rating

Answers are numbers drawn evenly from `[0, 1]`, the score is the number, and the top thousandth is
worthless. So the best of `n` fools the score with probability `1 - 0.999 ^ n` (`fooled`), which is
above `98%` at `4096` tries (`unchecked`).

* `climb_safe` -- double the number of tries only when `59` checked winners were all accepted. With
  probability above `95%` the rule never uses a number of tries that fools the score more than one time
  in ten.
* `climb_safe_bad_start` -- with a tolerated share of one in two thousand the first level is already bad. If it is checked
  before it is used, 12000 checks at each level give the same guarantee.
* `climb_safe_weak` -- if the checks at all levels are independent, `31` are enough instead of `59`, or `62` that miss half.
* `leap_safe` -- with 239 checks at each visit, the number of tries may grow eightfold between two visits.
* `climb_starts` -- with these checks the rule stops before the first doubling with probability at most `6%`.
* `rating_regret` -- rate `300` winners at each of `17` doublings and use the level with the highest total.
  It is worth at least half of what any number of tries is worth, less `0.24`, with probability above `29 / 30`.
  Rating numbers of tries that lie closer together brings the factor closer to `1`.
-/

open MeasureTheory ProbabilityTheory Set
open AISafetyAtlas.Goodhart.BestOfN AISafetyAtlas.Goodhart.PressurePolicy

namespace AISafetyAtlas.Examples.Goodhart.PressurePolicy

/-- Answers are numbers drawn evenly from `[0, 1]`, and the score of an answer is the number itself. -/
@[expose] public noncomputable def answers : Measure ℝ := volume.restrict (Icc 0 1)

public instance : IsProbabilityMeasure answers := ⟨by simp [answers]⟩

/-- The top thousandth of the answers fool the score. -/
@[expose] public def exploit : Set ℝ := Ioi (999 / 1000)

private theorem answers_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : answers.real (Iic a) = a := by
  have : Iic a ∩ Icc 0 1 = Icc 0 a := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans h1⟩⟩
  rw [answers, measureReal_restrict_apply measurableSet_Iic, this, Real.volume_real_Icc_of_le h0]
  simp

private theorem answers_exploit : answers.real exploit = 1 / 1000 := by
  have : exploit = (Iic (999 / 1000 : ℝ))ᶜ := by ext; simp [exploit]
  rw [this, probReal_compl_eq_one_sub measurableSet_Iic, answers_le (by norm_num) (by norm_num)]
  norm_num

/-- Keep the largest. -/
@[expose] public noncomputable def largest (n : ℕ) [NeZero n] (w : Fin n → ℝ) : Fin n :=
  (Finite.exists_max w).choose

public theorem largest_keepsBest (n : ℕ) [NeZero n] : KeepsBest (id : ℝ → ℝ) (largest n) :=
  fun w i => (Finite.exists_max w).choose_spec i

public theorem largest_measurable (n : ℕ) [NeZero n] :
    Measurable fun w : Fin n → ℝ => w (largest n w) := by
  have : (fun w : Fin n → ℝ => w (largest n w)) = fun w => ⨆ i, w i := by
    ext w
    exact le_antisymm (le_ciSup (Set.finite_range w).bddAbove _) (ciSup_le (largest_keepsBest n w))
  rw [this]
  exact .iSup fun i => measurable_pi_apply i

/-- No two answers have the same score. -/
public theorem no_ties (n : ℕ) :
    ∀ᵐ w ∂draws answers n, Function.Injective fun i => (id : ℝ → ℝ) (w i) :=
  draws_injective answers measurable_id (fun x => by
    rw [preimage_id, answers]
    exact Measure.restrict_apply_eq_zero' measurableSet_Icc |>.2
      (measure_mono_null inter_subset_left (by simp))) n

/-- How often the best of `n` fools the score. -/
public theorem fooled (n : ℕ) [NeZero n] :
    (draws answers n).real {w | w (largest n w) ∈ exploit} = 1 - (999 / 1000) ^ n := by
  have h : {w : Fin n → ℝ | w (largest n w) ∈ exploit} = {w | ∀ i, w i ∈ Iic (999 / 1000 : ℝ)}ᶜ := by
    ext w
    simp only [mem_ofPred_eq, exploit, mem_Ioi, mem_compl_iff, mem_Iic, not_forall, not_le]
    exact ⟨fun h => ⟨_, h⟩, fun ⟨i, hi⟩ => hi.trans_le (largest_keepsBest n w i)⟩
  rw [h, probReal_compl_eq_one_sub, draws_forall_mem, answers_le (by norm_num) (by norm_num)]
  have : {w : Fin n → ℝ | ∀ i, w i ∈ Iic (999 / 1000 : ℝ)} = univ.pi fun _ => Iic (999 / 1000) := by
    ext w; simp only [mem_ofPred_eq, mem_univ_pi]
  rw [this]; exact .univ_pi fun _ => measurableSet_Iic

/-- `c` independent checks. Check `i` rejects at level `j` when its number is at most `h j`. -/
@[expose] public def checks {c : ℕ} (h : ℕ → ℝ) (j : ℕ) (i : Fin c) : Set (Fin c → ℝ) :=
  {ω | ω i ≤ h j}

private theorem checks_measurable {c : ℕ} (h : ℕ → ℝ) (j : ℕ) (i : Fin c) :
    MeasurableSet (checks h j i) := measurable_pi_apply i measurableSet_Iic

private theorem checks_real {c : ℕ} {h : ℕ → ℝ} (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ 1) (j : ℕ)
    (i : Fin c) : (draws answers c).real (checks h j i) = h j := by
  rw [← answers_le (h0 j) (h1 j)]
  exact congrArg ENNReal.toReal ((measurePreserving_eval (fun _ : Fin c => answers) i).measure_preimage
    measurableSet_Iic.nullMeasurableSet)

private theorem checks_indep {c : ℕ} (h : ℕ → ℝ) (j : ℕ) :
    iIndepSet (checks (c := c) h j) (draws answers c) := by
  rw [iIndepSet_iff_meas_biInter (checks_measurable h j)]
  intro s
  exact (iIndepFun_pi (μ := fun _ : Fin c => answers) (X := fun _ => (id : ℝ → ℝ))
    fun _ => aemeasurable_id).measure_inter_preimage_eq_mul s (sets := fun _ => Iic (h j))
      fun _ _ => measurableSet_Iic

private instance (j : ℕ) : NeZero (2 ^ j) := ⟨by positivity⟩

/-- How often a winner at level `j`, the best of `2 ^ j`, fools the score. -/
@[expose] public noncomputable def rate (j : ℕ) : ℝ := 1 - (999 / 1000) ^ 2 ^ j

/-- **Checking 59 winners at each doubling keeps the share of fooled winners at `10%` or below, except
with probability below `5%`,** for any number of doublings. -/
public theorem climb_safe :
    (draws answers 59).real {ω | ∃ j, 1 / 10 < (draws answers (2 ^ j)).real
      {w | w (largest (2 ^ j) w) ∈ exploit} ∧ ω ∈ reaches (checks (c := 59) rate) j} < 1 / 20 := by
  have h0 : ∀ j, 0 ≤ rate j := fun j => sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  have h1 : ∀ j, rate j ≤ 1 := fun j => sub_le_self _ (by positivity)
  refine (doubling_overshoot_le answers (s := (id : ℝ → ℝ)) (B := exploit) measurableSet_Ioi
    (fun j => largest_keepsBest _) (fun j => largest_measurable _) (fun j => no_ties _)
    (by norm_num) (checks_measurable rate) (checks_indep rate)
    (fun j i => (checks_real h0 h1 j i).trans (fooled _).symm)
    (by rw [answers_exploit]; norm_num)).trans_lt (by norm_num)

private theorem pow_le {c : ℕ} (hc : 12000 ≤ c) : (1 - 1 / 2000 / 2 : ℝ) ^ c < 1 / 20 := by
  have h3 := Real.add_one_le_exp (-(1 / 4000) : ℝ)
  have hc' : (12000 : ℝ) ≤ c := by exact_mod_cast hc
  have h5 : (20 : ℝ) < Real.exp 3 := by
    have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc (20 : ℝ) < 2.718 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
  calc (1 - 1 / 2000 / 2 : ℝ) ^ c ≤ Real.exp (-(1 / 4000)) ^ c := pow_le_pow_left₀ (by norm_num) (by linarith) _
    _ = Real.exp (c * -(1 / 4000)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
    _ < _ := by rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; simpa using h5

/-- **From a start that is already bad**: one draw fools the score one time in a thousand, and only one in two thousand is
tolerated. If the first level counts as used only once it has passed its checks, then with `12000` checks or more at each level
a bad level is used with probability below `5%`. -/
public theorem climb_safe_bad_start {c : ℕ} (hc : 12000 ≤ c) :
    1 / 2000 < answers.real exploit ∧
    (draws answers c).real {ω | ∃ j, 1 / 2000 < (draws answers (2 ^ j)).real
      {w | w (largest (2 ^ j) w) ∈ exploit} ∧ ω ∈ reaches (checks (c := c) rate) (max j 1)} < 1 / 20 := by
  have h0 : ∀ j, 0 ≤ rate j := fun j => sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  have h1 : ∀ j, rate j ≤ 1 := fun j => sub_le_self _ (by positivity)
  refine ⟨by rw [answers_exploit]; norm_num, ?_⟩
  exact (doubling_overshoot_le_of_checked_start answers (s := (id : ℝ → ℝ)) (B := exploit) measurableSet_Ioi
    (fun j => largest_keepsBest _) (fun j => largest_measurable _) (fun j => no_ties _) (a := 1 / 2000)
    (by norm_num) (by norm_num) (checks_measurable rate) (checks_indep rate)
    (fun j i => (checks_real h0 h1 j i).trans (fooled _).symm)).trans_lt (pow_le hc)

/-- Independent checks at all levels. Check `i` at level `j` rejects when its number is at most `d * rate j`: it notices a bad winner
with the chance `d`. -/
@[expose] public def weakChecks {c : ℕ} (d : ℝ) (j : ℕ) (i : Fin c) : Set (ℕ × Fin c → ℝ) := {ω | ω (j, i) ≤ d * rate j}

/-- **31 checks are enough if all count together**, instead of `59`, and `31 / d` if each notices a bad winner only with the chance
`d`: with `62` checks that miss half, the share of fooled winners stays at `10%` or below, except with probability below `5%`. -/
public theorem climb_safe_weak {c : ℕ} {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hc : 31 ≤ c * d) :
    (Measure.infinitePi fun _ : ℕ × Fin c => answers).real {ω | ∃ j, 1 / 10 < (draws answers (2 ^ j)).real
      {w | w (largest (2 ^ j) w) ∈ exploit} ∧ ω ∈ reaches (weakChecks (c := c) d) j} < 1 / 20 := by
  have h0 : ∀ j, 0 ≤ d * rate j := fun j => mul_nonneg hd (sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num)))
  have h1 : ∀ j, d * rate j ≤ 1 := fun j =>
    mul_le_one₀ hd1 (sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))) (sub_le_self _ (by positivity))
  have hm : ∀ p : ℕ × Fin c, MeasurableSet (weakChecks (c := c) d p.1 p.2) := fun p => measurable_pi_apply p measurableSet_Iic
  refine (doubling_overshoot_le_exp answers (s := (id : ℝ → ℝ)) (B := exploit) measurableSet_Ioi
    (fun j => largest_keepsBest _) (fun j => largest_measurable _) (fun j => no_ties _) hd (fun j i => hm (j, i))
    ((iIndepSet_iff_meas_biInter hm).2 fun s => ?_) (fun j i => ?_)).trans_lt ?_
  · exact (iIndepFun_infinitePi (P := fun _ : ℕ × Fin c => answers) (X := fun _ => (id : ℝ → ℝ))
      fun _ => measurable_id).measure_inter_preimage_eq_mul s (sets := fun p => Iic (d * rate p.1)) fun _ _ => measurableSet_Iic
  · rw [fooled]
    refine ((answers_le (h0 j) (h1 j)).symm.trans ?_).le
    exact ((measurePreserving_eval_infinitePi (fun _ : ℕ × Fin c => answers) (j, i)).measureReal_preimage
      measurableSet_Iic.nullMeasurableSet).symm
  · rw [answers_exploit]
    have h5 : (20 : ℝ) < Real.exp 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (20 : ℝ) < 2.718 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
    calc _ ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
      _ < _ := by rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; simpa using h5

private instance (j : ℕ) : NeZero (8 ^ j) := ⟨by positivity⟩

/-- **Three doublings without a visit** need 239 checks at each visit for the same guarantee. -/
public theorem leap_safe :
    (draws answers 239).real {ω | ∃ j, 1 / 10 < (draws answers (8 ^ j)).real
      {w | w (largest (8 ^ j) w) ∈ exploit} ∧
      ω ∈ reaches (checks (c := 239) fun j => 1 - (999 / 1000) ^ 8 ^ j) j} < 1 / 20 := by
  have h0 : ∀ j : ℕ, (0 : ℝ) ≤ 1 - (999 / 1000) ^ 8 ^ j := fun j =>
    sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  have h1 : ∀ j : ℕ, 1 - (999 / 1000 : ℝ) ^ 8 ^ j ≤ 1 := fun j => sub_le_self _ (by positivity)
  refine (leap_overshoot_le answers (s := (id : ℝ → ℝ)) (B := exploit) measurableSet_Ioi (b := 8)
    (by norm_num) (sel := fun j => largest (8 ^ j)) (fun j => largest_keepsBest _)
    (fun j => largest_measurable _) (fun j => no_ties _) (a := 1 / 10) (by norm_num)
    (checks_measurable _) (checks_indep _) (fun j i => ?_) ?_).trans_lt (by norm_num)
  · rw [checks_real h0 h1, fooled]
  · rw [answers_exploit]; norm_num

/-- **The rule does not stop at once.** It gets past the first doubling, to two tries, with probability at
least `94%`. -/
public theorem climb_starts :
    (draws answers 59).real (reaches (checks (c := 59) rate) 1)ᶜ ≤ 6 / 100 := by
  have h0 : ∀ j, 0 ≤ rate j := fun j => sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  have h1 : ∀ j, rate j ≤ 1 := fun j => sub_le_self _ (by positivity)
  refine (stops_before_le (h := rate) (fun j i => (checks_real h0 h1 j i).le) 1).trans ?_
  simp [rate]; norm_num

/-- The rule matters here: without checks, `4096` tries make `98%` of the winners fool the score. -/
public theorem unchecked : 98 / 100 < rate 12 := by
  have h : (999 / 1000 : ℝ) ^ 2 ^ 12 = ((999 / 1000) ^ 64) ^ 64 := by
    rw [← pow_mul]; congr 1
  have h1 : (999 / 1000 : ℝ) ^ 64 ≤ 94 / 100 := by norm_num
  have h2 : ((999 / 1000 : ℝ) ^ 64) ^ 64 ≤ (94 / 100) ^ 64 := pow_le_pow_left₀ (by positivity) h1 _
  have h3 : (94 / 100 : ℝ) ^ 64 < 2 / 100 := by norm_num
  rw [rate, h]; linarith

/-- What an answer is worth: nothing if it fools the score, and otherwise its number. -/
@[expose] public noncomputable def worth : ℝ → ℝ := (Icc 0 (999 / 1000)).indicator id

private theorem worth_measurable : Measurable worth := measurable_id.indicator measurableSet_Icc

private theorem worth_mem (x : ℝ) : 0 ≤ worth x ∧ worth x ≤ 1 := by
  by_cases h : x ∈ Icc (0 : ℝ) (999 / 1000)
  · rw [worth, indicator_of_mem h]; exact ⟨h.1, h.2.trans (by norm_num)⟩
  · rw [worth, indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩

/-- Rate `300` winners, good or bad, at each of the `17` levels `1, 2, 4, …, 65536`. -/
@[expose] public noncomputable def rating (j : Fin 17) (i : Fin 300) (ω : Fin 300 → ℝ) : ℝ :=
  (checks (fun j => value answers (largest (2 ^ j)) worth) j i).indicator 1 ω

/-- A level with the highest total. -/
@[expose] public noncomputable def pick (ω : Fin 300 → ℝ) : Fin 17 :=
  (Finite.exists_max fun j => ∑ i, rating j i ω).choose

private theorem value_mem (j : ℕ) : 0 ≤ value answers (largest (2 ^ j)) worth ∧
    value answers (largest (2 ^ j)) worth ≤ 1 := by
  refine ⟨integral_nonneg fun _ => (worth_mem _).1, ?_⟩
  calc _ ≤ ∫ _w, (1 : ℝ) ∂draws answers (2 ^ j) := by
        refine integral_mono (.of_bound (worth_measurable.comp
          (largest_measurable _)).aestronglyMeasurable 1 (.of_forall fun w => ?_))
          (integrable_const _) fun w => (worth_mem _).2
        rw [Real.norm_eq_abs, abs_of_nonneg (worth_mem _).1]; exact (worth_mem _).2
    _ = 1 := by simp

/-- **Rating is nearly as good as knowing the best number of tries.** With `300` ratings at each of `17`
levels, the chosen level is worth at least half of what any number of tries up to `131072` is worth,
less `0.24`, except with probability below `1 / 30`. -/
public theorem rating_regret :
    (draws answers 300).real {ω | ∃ (n : ℕ) (best : (Fin n → ℝ) → Fin n) (j : Fin 17),
      KeepsBest (id : ℝ → ℝ) best ∧ (Measurable fun w : Fin n → ℝ => w (best w)) ∧
      2 ^ (j : ℕ) ≤ n ∧ (n : ℝ) ≤ 2 * (2 ^ (j : ℕ) : ℕ) ∧
      2 * value answers (largest (2 ^ (pick ω : ℕ))) worth + 2 * 2 * (12 / 100) <
        value answers best worth} < 1 / 30 := by
  have hr := checks_real (c := 300) (fun j => (value_mem j).1) (fun j => (value_mem j).2)
  refine (rate_and_pick_regret_le answers worth_measurable (fun x => (worth_mem x).1) (fun x => (worth_mem x).2)
    (fun n => no_ties n) (c := 300) (by norm_num) (N := fun j : Fin 17 => 2 ^ (j : ℕ))
    (fun j => by positivity) (sel := fun j => largest (2 ^ (j : ℕ)))
    (fun j => largest_keepsBest _) (fun j => largest_measurable _) (Y := rating)
    (fun j i => measurable_one.indicator (checks_measurable _ _ _)) (fun j i ω => ?_) (fun j => ?_)
    (fun j i => ?_) (pick := pick)
    (fun ω j => (Finite.exists_max fun j => ∑ i, rating j i ω).choose_spec j)
    (ε := 12 / 100) (by norm_num) (r := 2) (by norm_num)).trans_lt ?_
  · by_cases h : ω ∈ checks (fun j => value answers (largest (2 ^ j)) worth) j i <;>
      simp [rating, h]
  · exact (checks_indep _ _).iIndepFun_indicator
  · exact (integral_indicator_one (checks_measurable _ _ _)).trans (hr j i)
  · have h : Real.exp (-8) < 1 / 1100 := by
      have h1 := Real.exp_one_gt_d9
      rw [Real.exp_neg, ← one_div]
      refine one_div_lt_one_div_of_lt (by norm_num) ?_
      calc (1100 : ℝ) < 2.7 ^ 8 := by norm_num
        _ < Real.exp 1 ^ 8 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
        _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp (-2 * (300 : ℕ) * (12 / 100) ^ 2) ≤ Real.exp (-8) :=
      Real.exp_le_exp.2 (by norm_num)
    push_cast at h2 ⊢
    linarith

end AISafetyAtlas.Examples.Goodhart.PressurePolicy

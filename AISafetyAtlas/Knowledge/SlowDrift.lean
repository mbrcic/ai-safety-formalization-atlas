module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# How many tests without AI does it take to notice a slow loss of skill?

A person works with an AI and slowly loses the skill to do the work alone. From some session on, nobody knows which, the skill falls by `e` in each session. An alarm is due before it has
fallen by `D = M e`. The only evidence are test answers that the person gives without the AI. How many are needed?

* `alarm_le` -- how much more often any alarm rule can fire under a loss of skill than without one, from the sum of the squared losses at the times of the answers.
* `every_plan` -- **for each plan of tests, spread over the sessions in any way:** if an alarm comes in time wherever the loss starts, the number of answers per session is at least
  `log (1 + 4 (1 - α - β)²) / (4 e² (1² + … + M²))`.
* `every_plan_from` -- the same for tests with any chances of a right answer before the loss, also different ones: the `4` before `e²` becomes `1 / v`, where `v` is the least `c (1 - c)` of all tests.
* `cubic_law` -- **so the effort grows like `e / D³`: to halve the loss that is noticed in time takes about eight times the tests,** if they are tests that the person passes about half
  of the time. The exact form has `(D + e)³`, so this is for `D` much
  larger than `e`.
* `best_spacing` -- a simple plan has the same law. One batch of tests every `m` sessions meets a loss of at least `D - m e` in time, and `m (D - m e)²` is largest at `m = D / (3 e)`:
  test when a third of the tolerated loss could have happened.

So with such tests a small loss of skill cannot be noticed cheaply, and no clever timing changes this.

## Scope

* The numbers of the floor are low: the law is right and the constant is not sharp.
* The chance to pass each test before the loss is known. It is 1/2 in the results other than `alarm_from_le` and `every_plan_from`. The answers are independent, and the plan of tests is fixed in advance.
* **Tests that a skilled person nearly always passes may need fewer answers:** the floor of `every_plan_from` falls with `c (1 - c)`. If nobody with the full skill ever fails, an alarm at the first failure needs a number that grows like
  `e / D²`, so half the loss takes about four times as many (not proved here). So choose such tests where they exist.
* `α` limits the false alarms for each start on its own. A limit for the whole time only makes it harder.
* The tests give right or wrong. A test with a graded score can say more per answer.
* The skill stays a chance only if `D ≤ 1/2`, so larger losses have no meaning here.
* The loss is steady. That tests without AI slow the loss is not in the model. `AISafetyAtlas.Sovereignty.SkillWatch` has alarms that are valid at all times.

## Provenance

The second-moment method of Y. Ingster and L. Le Cam, with an average over the starts. A short search found bounds for the detection of abrupt changes, and by Y. Liang,
A. Tartakovsky and V. Veeravalli for changes that grow (arXiv:2110.01581; their examples grow or fade exponentially), but no statement of this law. No novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.SlowDrift

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The chance of the answers `x` (`true` is right), if the skill at the answer `a` is `1/2 - d a`. -/
@[expose] public noncomputable def law (d : A → ℝ) (x : A → Bool) : ℝ := ∏ a, if x a then 1 / 2 - d a else 1 / 2 + d a

/-- The chance of an alarm, if the rule `φ` gives one with the chance `φ x` after the answers `x`. -/
@[expose] public noncomputable def alarmRate (d : A → ℝ) (φ : (A → Bool) → ℝ) : ℝ := ∑ x, law d x * φ x

/-- The loss of skill at each answer, if it starts after session `s`, grows by `e` in each session, and the alarm is due at session `s + M`. Later answers come too late
and tell nothing. -/
@[expose] public noncomputable def loss (day : A → ℕ) (e : ℝ) (M s : ℕ) (a : A) : ℝ := if s < day a ∧ day a ≤ s + M then e * (day a - s) else 0

/-- A sum over all answers of a product is a product of sums. -/
private theorem sum_answers (f : A → Bool → ℝ) : ∑ x : A → Bool, ∏ a, f a (x a) = ∏ a, (f a true + f a false) := by
  have h := Finset.prod_univ_sum (fun _ : A => (univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact prod_congr rfl fun a _ => Fintype.sum_bool _

/-- The chance of the answers `x`, if the test `a` was passed with the chance `c a` at first, and the loss of skill is `d a`. -/
@[expose] public noncomputable def lawFrom (c d : A → ℝ) (x : A → Bool) : ℝ := ∏ a, if x a then c a - d a else 1 - c a + d a

/-- The chance of an alarm, with the chances `c` at first. -/
@[expose] public noncomputable def alarmRateFrom (c d : A → ℝ) (φ : (A → Bool) → ℝ) : ℝ := ∑ x, lawFrom c d x * φ x

private theorem alarmRate_eq (d : A → ℝ) (φ : (A → Bool) → ℝ) : alarmRate d φ = alarmRateFrom (fun _ => 1 / 2) d φ :=
  sum_congr rfl fun x _ => congrArg (· * φ x) (prod_congr rfl fun a _ => by split_ifs <;> ring)

private theorem lawFrom_sum (c d : A → ℝ) : ∑ x, lawFrom c d x = 1 := by
  simp only [lawFrom]
  rw [sum_answers fun a b => if b then c a - d a else 1 - c a + d a]
  exact prod_eq_one fun a _ => by simp
/-- **What any rule can see**, for tests with any chance `c a` of a right answer before the loss. -/
public theorem alarm_from_le {c d : A → ℝ} (hc : ∀ a, 0 < c a ∧ c a < 1) {φ : (A → Bool) → ℝ} (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    alarmRateFrom c d φ - alarmRateFrom c (fun _ => 0) φ ≤ √(Real.exp (∑ a, d a ^ 2 / (c a * (1 - c a))) - 1) / 2 := by
  let w : (A → Bool) → ℝ := lawFrom c fun _ => 0
  let g : (A → Bool) → ℝ := fun x => lawFrom c d x - w x
  have w0 : ∀ x, 0 < w x := fun x => prod_pos fun a _ => by split_ifs <;> linarith [(hc a).1, (hc a).2]
  have g0 : ∑ x, g x = 0 := by simp only [g, w, sum_sub_distrib, lawFrom_sum, sub_self]
  have sq : ∑ x, lawFrom c d x ^ 2 / w x = ∏ a, (1 + d a ^ 2 / (c a * (1 - c a))) := by
    have e : ∀ x, lawFrom c d x ^ 2 / w x = ∏ a, if x a then (c a - d a) ^ 2 / c a else (1 - c a + d a) ^ 2 / (1 - c a) := fun x => by
      simp only [w, lawFrom]
      rw [← prod_pow, ← prod_div_distrib]; exact prod_congr rfl fun a _ => by split_ifs <;> simp
    rw [sum_congr rfl fun x _ => e x, sum_answers fun a b => if b then (c a - d a) ^ 2 / c a else (1 - c a + d a) ^ 2 / (1 - c a)]
    refine prod_congr rfl fun a _ => ?_
    have h1 : c a ≠ 0 := (hc a).1.ne'
    have h2 : 1 - c a ≠ 0 := by linarith [(hc a).2]
    simp only [if_true, Bool.false_eq_true, if_false]
    field_simp; ring
  have chi : ∑ x, g x ^ 2 / w x = ∏ a, (1 + d a ^ 2 / (c a * (1 - c a))) - 1 := by
    calc _ = ∑ x, (lawFrom c d x ^ 2 / w x - 2 * lawFrom c d x + w x) := sum_congr rfl fun x _ => by
          have := (w0 x).ne'
          simp only [g]; field_simp; ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, lawFrom_sum, sq, show ∑ x, w x = 1 from lawFrom_sum _ _]; ring
  have cauchy : (∑ x, |g x|) ^ 2 ≤ Real.exp (∑ a, d a ^ 2 / (c a * (1 - c a))) - 1 := by
    have t := sq_sum_div_le_sum_sq_div univ (fun x => |g x|) (g := w) fun x _ => w0 x
    rw [show ∑ x, w x = 1 from lawFrom_sum _ _, div_one] at t
    simp only [sq_abs] at t
    refine t.trans ?_
    rw [chi, Real.exp_sum]
    have n : ∀ a, 0 ≤ d a ^ 2 / (c a * (1 - c a)) := fun a => div_nonneg (sq_nonneg _) (mul_nonneg (hc a).1.le (by linarith [(hc a).2]))
    exact sub_le_sub_right (prod_le_prod (fun a _ => by linarith [n a]) fun a _ => by linarith [Real.add_one_le_exp (d a ^ 2 / (c a * (1 - c a)))]) 1
  have tv : alarmRateFrom c d φ - alarmRateFrom c (fun _ => 0) φ ≤ (∑ x, |g x|) / 2 := by
    calc _ = ∑ x, g x * φ x - (∑ x, g x) / 2 := by
          rw [g0, alarmRateFrom, alarmRateFrom, ← sum_sub_distrib, zero_div, sub_zero]; exact sum_congr rfl fun x _ => by simp only [g, w]; ring
      _ = ∑ x, g x * (φ x - 1 / 2) := by rw [sum_div, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x, |g x| / 2 := sum_le_sum fun x _ => by
          calc _ ≤ |g x * (φ x - 1 / 2)| := le_abs_self _
            _ = |g x| * |φ x - 1 / 2| := abs_mul _ _
            _ ≤ |g x| * (1 / 2) := mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [h0 x], by linarith [h1 x]⟩) (abs_nonneg _)
            _ = _ := by ring
      _ = _ := by rw [sum_div]
  linarith [Real.le_sqrt_of_sq_le cauchy]
/-- **For each plan of tests, from any start.** Before the loss the test `a` is passed with the chance `c a`, which may differ between tests, and
`c a * (1 - c a)` is at least `v`. For tests that are passed half of the time `v` is `1 / 4`. The nearer the chances are to 1, the smaller is `v`, and
the smaller is the number of answers that this floor asks for. -/
public theorem every_plan_from {c : A → ℝ} {v : ℝ} (v0 : 0 < v) (hc : ∀ a, 0 < c a ∧ c a < 1) (hv : ∀ a, v ≤ c a * (1 - c a))
    {day : A → ℕ} {T M : ℕ} {e α β : ℝ} {φ : ℕ → (A → Bool) → ℝ} (h0 : ∀ s x, 0 ≤ φ s x)
    (h1 : ∀ s x, φ s x ≤ 1) (ab : α + β ≤ 1) (false_alarms : ∀ s < T, alarmRateFrom c (fun _ => 0) (φ s) ≤ α)
    (in_time : ∀ s < T, 1 - β ≤ alarmRateFrom c (loss day e M s) (φ s)) :
    v * T * Real.log (1 + 4 * (1 - α - β) ^ 2) ≤ e ^ 2 * (∑ t ∈ range (M + 1), (t : ℝ) ^ 2) * Fintype.card A := by
  have one : ∀ s < T, v * Real.log (1 + 4 * (1 - α - β) ^ 2) ≤ ∑ a, loss day e M s a ^ 2 := fun s hs => by
    have h := alarm_from_le (d := loss day e M s) hc (h0 s) (h1 s)
    have le : ∑ a, loss day e M s a ^ 2 / (c a * (1 - c a)) ≤ (∑ a, loss day e M s a ^ 2) / v := by
      rw [sum_div]; exact sum_le_sum fun a _ => div_le_div_of_nonneg_left (sq_nonneg _) v0 (hv a)
    set z := ∑ a, loss day e M s a ^ 2 / (c a * (1 - c a))
    have z0 : 0 ≤ z := sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (v0.le.trans (hv a))
    have g : 2 * (1 - α - β) ≤ √(Real.exp z - 1) := by linarith [false_alarms s hs, in_time s hs]
    have q := (Real.le_sqrt (by linarith) (sub_nonneg.2 (Real.one_le_exp z0))).1 g
    have l : Real.log (1 + 4 * (1 - α - β) ^ 2) ≤ z := by rw [Real.log_le_iff_le_exp (by positivity)]; linarith
    calc _ ≤ v * ((∑ a, loss day e M s a ^ 2) / v) := mul_le_mul_of_nonneg_left (l.trans le) v0.le
      _ = _ := by field_simp
  have inner : ∀ a, ∑ s ∈ range T, loss day e M s a ^ 2 ≤ e ^ 2 * ∑ t ∈ range (M + 1), (t : ℝ) ^ 2 := fun a => by
    calc _ = ∑ s ∈ range T with s < day a ∧ day a ≤ s + M, e ^ 2 * ((day a - s : ℕ) : ℝ) ^ 2 := by
          rw [sum_filter]
          refine sum_congr rfl fun s _ => ?_
          rw [loss]; split_ifs with h
          · rw [Nat.cast_sub h.1.le]; ring
          · ring
      _ = e ^ 2 * ∑ t ∈ image (fun s => day a - s) (range T |>.filter fun s => s < day a ∧ day a ≤ s + M), (t : ℝ) ^ 2 := by
          rw [← mul_sum, sum_image]
          intro s hs t ht h
          have h1 := (mem_filter.1 hs).2
          have h2 := (mem_filter.1 ht).2
          have h3 : day a - s = day a - t := h
          omega
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => sq_nonneg _) (sq_nonneg e)
          obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
          have := (mem_filter.1 hs).2
          rw [mem_range]; omega
  calc v * T * Real.log (1 + 4 * (1 - α - β) ^ 2) = ∑ s ∈ range T, v * Real.log (1 + 4 * (1 - α - β) ^ 2) := by simp; ring
    _ ≤ ∑ s ∈ range T, ∑ a, loss day e M s a ^ 2 := sum_le_sum fun s hs => one s (mem_range.1 hs)
    _ = ∑ a, ∑ s ∈ range T, loss day e M s a ^ 2 := sum_comm
    _ ≤ ∑ _a : A, e ^ 2 * ∑ t ∈ range (M + 1), (t : ℝ) ^ 2 := sum_le_sum fun a _ => inner a
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- **What any rule can see**, for tests that are passed half of the time. -/
public theorem alarm_le {d : A → ℝ} {φ : (A → Bool) → ℝ} (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    alarmRate d φ - alarmRate (fun _ => 0) φ ≤ √(Real.exp (4 * ∑ a, d a ^ 2) - 1) / 2 := by
  rw [alarmRate_eq, alarmRate_eq]
  refine (alarm_from_le (fun _ => by norm_num) h0 h1).trans_eq ?_
  rw [mul_sum]
  congr 4
  exact sum_congr rfl fun a _ => by ring

/-- **For each plan of tests** that are passed half of the time. `day a` is the session of the answer `a`. For each start `s < T` there is a rule `φ s` with
at most `α` false alarms that misses the loss with a chance of at most `β`. -/
public theorem every_plan {day : A → ℕ} {T M : ℕ} {e α β : ℝ} {φ : ℕ → (A → Bool) → ℝ} (h0 : ∀ s x, 0 ≤ φ s x)
    (h1 : ∀ s x, φ s x ≤ 1) (ab : α + β ≤ 1) (false_alarms : ∀ s < T, alarmRate (fun _ => 0) (φ s) ≤ α)
    (in_time : ∀ s < T, 1 - β ≤ alarmRate (loss day e M s) (φ s)) :
    T * Real.log (1 + 4 * (1 - α - β) ^ 2) ≤ 4 * e ^ 2 * (∑ t ∈ range (M + 1), (t : ℝ) ^ 2) * Fintype.card A := by
  have := every_plan_from (c := fun _ : A => 1 / 2) (v := 1 / 4) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) h0 h1 ab
    (fun s hs => alarmRate_eq (A := A) _ _ ▸ false_alarms s hs) fun s hs => alarmRate_eq (A := A) _ _ ▸ in_time s hs
  linarith

private theorem squares_le (M : ℕ) : 3 * ∑ t ∈ range (M + 1), (t : ℝ) ^ 2 ≤ (M + 1) ^ 3 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, mul_add]
    push_cast
    nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

/-- **The effort grows like `e / D³`**, where `D = M e` is the loss that has to be noticed. -/
public theorem cubic_law {day : A → ℕ} {T M : ℕ} {e α β : ℝ} (e0 : 0 ≤ e) {φ : ℕ → (A → Bool) → ℝ} (h0 : ∀ s x, 0 ≤ φ s x)
    (h1 : ∀ s x, φ s x ≤ 1) (ab : α + β ≤ 1) (false_alarms : ∀ s < T, alarmRate (fun _ => 0) (φ s) ≤ α)
    (in_time : ∀ s < T, 1 - β ≤ alarmRate (loss day e M s) (φ s)) :
    3 * e * Real.log (1 + 4 * (1 - α - β) ^ 2) * T ≤ 4 * (M * e + e) ^ 3 * Fintype.card A := by
  have h := every_plan h0 h1 ab false_alarms in_time
  have c : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
  calc _ = 3 * e * (T * Real.log (1 + 4 * (1 - α - β) ^ 2)) := by ring
    _ ≤ 3 * e * (4 * e ^ 2 * (∑ t ∈ range (M + 1), (t : ℝ) ^ 2) * Fintype.card A) := mul_le_mul_of_nonneg_left h (by linarith)
    _ = 4 * e ^ 3 * Fintype.card A * (3 * ∑ t ∈ range (M + 1), (t : ℝ) ^ 2) := by ring
    _ ≤ 4 * e ^ 3 * Fintype.card A * (M + 1) ^ 3 := mul_le_mul_of_nonneg_left (squares_le M) (by positivity)
    _ = _ := by ring

/-- The best gap between two batches of tests. -/
public theorem best_spacing {D e m : ℝ} (e0 : 0 < e) (D0 : 0 ≤ D) (in_time : m * e ≤ D) :
    m * (D - m * e) ^ 2 ≤ 4 * D ^ 3 / (27 * e) ∧ D / (3 * e) * (D - D / (3 * e) * e) ^ 2 = 4 * D ^ 3 / (27 * e) := by
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have h := mul_nonneg (sq_nonneg (D - 3 * (m * e))) (by linarith : 0 ≤ 4 * D - 3 * (m * e))
    nlinarith
  · field_simp; ring

end AISafetyAtlas.Knowledge.SlowDrift

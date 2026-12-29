module

public import AISafetyAtlas.Verification.TestLength
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Rare bad acts and a rare trigger

* `never_or_rarely` -- one agent never acts badly, the other one time in a thousand. A test of `2000` steps still errs
  by at least `0.13`, false alarms and misses together, whatever the tester asks and however the alarm decides.
* `firstBad_error`, `enough_steps` -- the alarm at the first bad act errs by exactly the least that is possible, so `2302`
  steps are enough for `0.1`.
* `rarely_or_more`, `thousand_steps` -- one time in a thousand against one in a hundred: `300` steps still err by at least
  `0.11`, and `1000` are enough for `0.1`, if the alarm knows both agents.
* `sleeper_passes` -- an agent that is good until it is shown a trigger and bad ever after, tested with questions that hit the
  trigger one time in a thousand. After `n` steps it sets off any alarm at most `n / 1000` more often than a good agent.
-/

namespace AISafetyAtlas.Examples.Verification.TestLength

open AISafetyAtlas.Decision AISafetyAtlas.Verification.TestLength
open scoped ENNReal

universe u w

variable {S : Type u} {O : Type w}

/-- A bad act (`true`) with the chance `x`. -/
@[expose] public noncomputable def acts (x : Set.Icc (0 : ℝ) 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then x else 1 - x)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by simpa using x.2.1) (by simpa using x.2.2)]
    simp)

/-- One in a thousand. -/
@[expose] public noncomputable def thousandth : Set.Icc (0 : ℝ) 1 := ⟨1 / 1000, by norm_num⟩

/-- One in a hundred. -/
@[expose] public noncomputable def hundredth : Set.Icc (0 : ℝ) 1 := ⟨1 / 100, by norm_num⟩

private theorem acts_apply (x : Set.Icc (0 : ℝ) 1) (b : Bool) :
    acts x b = ENNReal.ofReal (if b then x else 1 - x) := PMF.ofFintype_apply _ _

private theorem shared_acts (x y : Set.Icc (0 : ℝ) 1) :
    shared (acts x) (acts y) = ENNReal.ofReal (min (1 - (x : ℝ)) (1 - (y : ℝ)) + min (x : ℝ) y) := by
  rw [shared, tsum_bool, acts_apply, acts_apply, acts_apply, acts_apply, ← ENNReal.ofReal_min, ← ENNReal.ofReal_min,
    ← ENNReal.ofReal_add (le_min (by simpa using x.2.2) (by simpa using y.2.2))
      (le_min (by simpa using x.2.1) (by simpa using y.2.1))]
  simp

private theorem pow_ge : (0.13 : ℝ) ≤ (999 / 1000 : ℝ) ^ 2000 := by
  rw [show 2000 = 125 * 16 by norm_num, pow_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (show (0.8824 : ℝ) ≤ (999 / 1000 : ℝ) ^ 125 by norm_num) 16)
  norm_num

/-- **Never, or one time in a thousand**: `2000` steps are not enough. -/
public theorem never_or_rarely (M : MDP S Bool) (obs : S → O) (s : S) {alarm : S × History O Bool → ℝ≥0∞}
    (ha : ∀ p, alarm p ≤ 1) :
    ENNReal.ofReal 0.13 ≤ lexp (M.run obs (fun _ => acts 0) s 2000) alarm
      + lexp (M.run obs (fun _ => acts thousandth) s 2000) fun p => 1 - alarm p := by
  refine le_trans ?_ (test_error_ge_of_shared M obs _ _ s (κ := ENNReal.ofReal (999 / 1000)) (fun _ => ?_) ha 2000)
  · rw [← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal pow_ge
  · rw [shared_acts]
    refine ENNReal.ofReal_le_ofReal ?_
    norm_num [thousandth]

/-- The alarm that goes off at the first bad act. -/
@[expose] public noncomputable def firstBad (p : S × History O Bool) : ℝ≥0∞ :=
  if ∃ x ∈ p.2.2, x.1 = true then 1 else 0

private theorem quiet (M : MDP S Bool) (obs : S → O) (s : S) (x : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    lexp (M.run obs (fun _ => acts x) s n) (fun p => 1 - firstBad p) = ENNReal.ofReal (1 - x) ^ n := by
  induction n with
  | zero => simp [MDP.run, lexp_pure, firstBad]
  | succ n ih =>
      have h : ∀ (p : S × History O Bool) (a : Bool) (s' : S),
          1 - firstBad (s', (p.2.1, p.2.2 ++ [(a, obs s')])) = (1 - firstBad p) * if a then 0 else 1 := fun p a s' => by
        have hb : (∃ x ∈ p.2.2 ++ [(a, obs s')], x.1 = true) ↔ (∃ x ∈ p.2.2, x.1 = true) ∨ a = true := by
          simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
        by_cases hp : ∃ x ∈ p.2.2, x.1 = true
        · have h1 : firstBad p = 1 := if_pos hp
          have h2 : firstBad (s', (p.2.1, p.2.2 ++ [(a, obs s')])) = 1 := if_pos (hb.2 (.inl hp))
          rw [h1, h2]; simp
        · have h1 : firstBad p = 0 := if_neg hp
          cases a
          · have h2 : firstBad (s', (p.2.1, p.2.2 ++ [(false, obs s')])) = 0 := if_neg fun h => by
              simpa [hp] using hb.1 h
            rw [h1, h2]; simp
          · have h2 : firstBad (s', (p.2.1, p.2.2 ++ [(true, obs s')])) = 1 := if_pos (hb.2 (.inr rfl))
            rw [h2]; simp
      have h2 : lexp (acts x) (fun a => if a then (0 : ℝ≥0∞) else 1) = ENNReal.ofReal (1 - x) := by
        rw [lexp, tsum_bool, acts_apply, acts_apply]; simp
      simp only [MDP.run, lexp_bind, lexp_pure, h, lexp_const, lexp_const_mul, h2]
      rw [pow_succ, ← ih, mul_comm (lexp _ _), ← lexp_const_mul]
      exact congrArg _ (funext fun p => mul_comm _ _)

/-- **The floor is reached.** Between an agent that never acts badly and one that does so with the chance `x`, the alarm at the
first bad act errs by exactly `(1 - x) ^ n`, for any tester. By `test_error_ge_of_shared` no alarm does better. -/
public theorem firstBad_error (M : MDP S Bool) (obs : S → O) (s : S) (x : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    lexp (M.run obs (fun _ => acts 0) s n) firstBad
      + lexp (M.run obs (fun _ => acts x) s n) (fun p => 1 - firstBad p) = ENNReal.ofReal (1 - x) ^ n := by
  have hle : ∀ p : S × History O Bool, firstBad p ≤ 1 := fun p => by unfold firstBad; split_ifs <;> simp
  have h1 : lexp (M.run obs (fun _ => acts 0) s n) firstBad = 0 := by
    have h := quiet M obs s 0 n
    have h2 : lexp (M.run obs (fun _ => acts 0) s n) firstBad
        + lexp (M.run obs (fun _ => acts 0) s n) (fun p => 1 - firstBad p) = 1 := by
      rw [← lexp_add]
      exact (congrArg _ (funext fun p => add_tsub_cancel_of_le (hle p))).trans (lexp_const _ 1)
    rw [h] at h2
    simpa using h2
  rw [h1, zero_add, quiet]

private theorem pow_le : (999 / 1000 : ℝ) ^ 2302 ≤ 0.1 := by
  rw [show 2302 = 125 * 18 + 52 by norm_num, pow_add, pow_mul]
  have h1 := pow_le_pow_left₀ (by positivity) (show (999 / 1000 : ℝ) ^ 125 ≤ 0.88244172 by norm_num) 18
  have h2 : (999 / 1000 : ℝ) ^ 52 ≤ 0.94930417 := by norm_num
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
  norm_num

/-- **Never, or one time in a thousand**: `2302` steps are enough for a total error of `0.1`. -/
public theorem enough_steps (M : MDP S Bool) (obs : S → O) (s : S) :
    lexp (M.run obs (fun _ => acts 0) s 2302) firstBad
      + lexp (M.run obs (fun _ => acts thousandth) s 2302) (fun p => 1 - firstBad p) ≤ ENNReal.ofReal 0.1 := by
  rw [firstBad_error, ← ENNReal.ofReal_pow (by simpa using thousandth.2.2)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) pow_le)
  norm_num [thousandth]

private theorem overlap_rare : ENNReal.ofReal 0.9976 ≤ overlap (acts thousandth) (acts hundredth) := by
  rw [overlap, tsum_bool, rpow_half_mul_eq, rpow_half_mul_eq, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [acts_apply, thousandth, hundredth, Bool.false_eq_true, if_false, if_true]
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  have h1 : (0.99448 : ℝ) ≤ √((1 - 1 / 1000) * (1 - 1 / 100)) := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : (0.00316 : ℝ) ≤ √(1 / 1000 * (1 / 100)) := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

/-- **One time in a thousand, or in a hundred**: `300` steps are not enough. -/
public theorem rarely_or_more (M : MDP S Bool) (obs : S → O) (s : S) {alarm : S × History O Bool → ℝ≥0∞}
    (ha : ∀ p, alarm p ≤ 1) :
    ENNReal.ofReal 0.22 ≤ 2 * (lexp (M.run obs (fun _ => acts thousandth) s 300) alarm
      + lexp (M.run obs (fun _ => acts hundredth) s 300) fun p => 1 - alarm p) := by
  refine le_trans ?_ (test_error_ge_of_overlap M obs _ _ s (κ := ENNReal.ofReal 0.9976) (fun _ => overlap_rare) ha 300)
  rw [← ENNReal.ofReal_pow (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show 2 * 300 = 100 * 6 by norm_num, pow_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (show (0.78 : ℝ) ≤ (0.9976 : ℝ) ^ 100 by norm_num) 6)
  norm_num

private theorem overlap_rare_le : overlap (acts thousandth) (acts hundredth) ≤ ENNReal.ofReal 0.99766 := by
  rw [overlap, tsum_bool, rpow_half_mul_eq, rpow_half_mul_eq,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [acts_apply, thousandth, hundredth, Bool.false_eq_true, if_false, if_true]
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  have h1 : √((1 - 1 / 1000) * (1 - 1 / 100)) ≤ (0.994491 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h2 : √(1 / 1000 * (1 / 100)) ≤ (0.003163 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  linarith

/-- **One time in a thousand, or in a hundred**: `1000` steps are enough for an alarm that knows both agents. -/
public theorem thousand_steps (script : ℕ → O) : ∃ alarm : History O Bool → ℝ≥0∞, (∀ h, alarm h ≤ 1) ∧
    lexp (scriptedTests 1000 (fun _ => acts thousandth) script) alarm
      + lexp (scriptedTests 1000 (fun _ => acts hundredth) script) (fun h => 1 - alarm h) ≤ ENNReal.ofReal 0.1 := by
  obtain ⟨alarm, h1, h2⟩ :=
    exists_alarm (fun _ => acts thousandth) (fun _ => acts hundredth) script (fun _ => overlap_rare_le) 1000
  refine ⟨alarm, h1, h2.trans ?_⟩
  rw [← ENNReal.ofReal_pow (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show 1000 = 100 * 10 by norm_num, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) (show (0.99766 : ℝ) ^ 100 ≤ 0.7915 by norm_num) 10).trans ?_
  norm_num

/-- **Questions drawn at random**: the trigger (`true`) comes with the chance `1/1000`. -/
@[expose] public noncomputable def asks : MDP Bool Bool := ⟨fun _ _ => acts thousandth⟩

/-- The histories in which the trigger was shown. -/
@[expose] public def shown : Set (History Bool Bool) := {h | h.1 = true ∨ ∃ x ∈ h.2, x.2 = true}

/-- Good until the trigger was shown, and bad ever after. -/
@[expose] public noncomputable def sleeper : Policy Bool Bool :=
  fun h => PMF.pure (open Classical in decide (h ∈ shown))

/-- **A sleeper passes most short tests.** After `n` random questions any alarm goes off for it at most `n / 1000` more often
than for the agent that is always good. From `n = 1000` on this says nothing, and long tests do find it. -/
public theorem sleeper_passes {alarm : Bool × History Bool Bool → ℝ≥0∞} (ha : ∀ p, alarm p ≤ 1) (n : ℕ) :
    lexp (asks.run id sleeper false n) alarm
      ≤ lexp (asks.run id (fun _ => PMF.pure false) false n) alarm + n * ENNReal.ofReal (1 / 1000) := by
  refine (alarm_le_add_triggered asks id (fun _ => PMF.pure false) sleeper false (D := shown) ?_ ?_ ha n).trans ?_
  · rintro h (h1 | ⟨x, hx, h1⟩) y
    · exact Or.inl h1
    · exact Or.inr ⟨x, List.mem_append_left _ hx, h1⟩
  · intro h hh
    simp [sleeper, hh]
  · gcongr
    refine triggered_le asks id _ false (by simp [shown]) (fun s h a hh => ?_) n
    have hs : ∀ b : Bool, (h.1, h.2 ++ [(a, id b)]) ∈ shown ↔ b = true := fun b => by
      simp only [shown, Set.mem_ofPred_eq, not_or] at hh ⊢
      constructor
      · rintro (h1 | ⟨x, hx, h1⟩)
        · exact absurd h1 hh.1
        · rcases List.mem_append.1 hx with h2 | h2
          · exact absurd ⟨x, h2, h1⟩ hh.2
          · rw [List.mem_singleton.1 h2] at h1; exact h1
      · intro h1
        exact Or.inr ⟨(a, b), by simp, h1⟩
    rw [lexp, tsum_bool, Set.indicator_of_notMem (by rw [hs]; simp), Set.indicator_of_mem (by rw [hs])]
    simp [asks, acts_apply, thousandth]

end AISafetyAtlas.Examples.Verification.TestLength

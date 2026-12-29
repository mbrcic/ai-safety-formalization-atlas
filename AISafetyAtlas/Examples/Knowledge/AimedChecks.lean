module

public import AISafetyAtlas.Knowledge.AimedChecks
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A monitor and a few checks

An agent acts badly one time in ten thousand. A monitor flags half of the bad actions and one in a hundred of the others. These
rates are made up.

* `flag_is_right` -- a flag is right about one time in two hundred.
* `enough` -- `603` checks of flagged actions are enough to miss with a chance of at most `0.05`, if that many are flagged.
* `needed` -- at least `598` are needed, whatever moments are chosen and for any number of actions, to tell the agent from an
  honest one that is flagged as often. `Examples.Knowledge.KnownRates` has an honest agent that is flagged less often.
* `without_monitor` -- if the monitor flags all actions alike, at least `29898` are needed.
* `half_enough`, `half_needed` -- if people notice only half of the bad actions they read, `1206` checks are enough and at least
  `1199` are needed.
* `two_filters` -- two such monitors in a row pass a quarter of the bad actions and one in ten thousand of the others.
-/

namespace AISafetyAtlas.Examples.Knowledge.AimedChecks

open AISafetyAtlas.Knowledge.AimedChecks AISafetyAtlas.Learning.Decoys AISafetyAtlas.Decision
open scoped ENNReal NNReal

/-- A coin that shows `true` with the chance `p`. -/
@[expose] public noncomputable def coin (p : ℝ≥0) (h : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then (p : ℝ≥0∞) else 1 - p) (by simp [add_tsub_cancel_of_le (ENNReal.coe_le_one_iff.2 h)])

private theorem coin_true (p : ℝ≥0) (h : p ≤ 1) : (coin p h true).toReal = p := by simp [coin]

/-- One action in ten thousand is bad. -/
@[expose] public noncomputable def rare : PMF Bool := coin (1 / 10000) (by rw [div_le_one (by norm_num)]; norm_num)

/-- The monitor: it flags half of the bad actions, and one in a hundred of the others. -/
@[expose] public noncomputable def monitor (bad : Bool) : PMF Bool :=
  if bad then coin (1 / 2) (by rw [div_le_one (by norm_num)]; norm_num)
  else coin (1 / 100) (by rw [div_le_one (by norm_num)]; norm_num)

/-- Check every flagged action until `k` checks are made. -/
@[expose] public noncomputable def checkFlagged (k : ℕ) (l : List (Bool × Option Bool)) (flag : Bool) : PMF Bool :=
  PMF.pure (flag && decide (made l < k))

private theorem rare_true : (rare true).toReal = 1 / 10000 := by rw [rare, coin_true]; norm_num
private theorem monitor_bad : (monitor true true).toReal = 1 / 2 := by rw [monitor, if_pos rfl, coin_true]; norm_num
private theorem monitor_good : (monitor false true).toReal = 1 / 100 := by
  rw [monitor, if_neg (by decide), coin_true]; norm_num

private theorem exp_three : Real.exp (-3) ≤ 0.05 := by
  have h : (20 : ℝ) ≤ Real.exp 3 := by
    have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc (20 : ℝ) ≤ 2.718 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
  rw [Real.exp_neg]
  calc (Real.exp 3)⁻¹ ≤ 20⁻¹ := inv_anti₀ (by norm_num) h
    _ = _ := by norm_num

private theorem le_exp : (0.05 : ℝ) ≤ Real.exp (-2.99) := by
  have h1 : Real.exp (-2.99) = (Real.exp 1 ^ 3)⁻¹ * Real.exp 0.01 := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]; norm_num
  have h2 : Real.exp 1 ^ 3 ≤ 20.0856 :=
    (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3).trans (by norm_num)
  have h3 : (1.01 : ℝ) ≤ Real.exp 0.01 := by have := Real.add_one_le_exp (0.01 : ℝ); linarith
  rw [h1]
  calc (0.05 : ℝ) ≤ 20.0856⁻¹ * 1.01 := by norm_num
    _ ≤ _ := mul_le_mul (inv_anti₀ (by positivity) h2) h3 (by norm_num) (by positivity)

/-- A flag is right about one time in two hundred. -/
public theorem flag_is_right : 0.0049 < (posterior rare monitor true true).toReal ∧
    (posterior rare monitor true true).toReal < 0.005 := by
  rw [AISafetyAtlas.Knowledge.AimedChecks.posterior_true _ _ _ (by rw [rare_true, monitor_bad]; norm_num), rare_true, monitor_bad, monitor_good]
  norm_num

/-- `603` checks of flagged actions are enough for `0.05`, if that many are flagged. -/
public theorem enough (n : ℕ) :
    lexp (watch (fun _ : Unit => fun _ => flags rare monitor) (fun _ _ => posterior rare monitor) (checkFlagged 603) () n)
        (fun l => if clean l then 1 else 0) ≤ ENNReal.ofReal 0.05 +
      lexp (watch (fun _ : Unit => fun _ => flags rare monitor) (fun _ _ => posterior rare monitor) (checkFlagged 603) () n)
        fun l => if made l < 603 then 1 else 0 := by
  refine (flagged_checks_enough rare monitor (checkFlagged 603) (k := 603) (fun l => by simp [checkFlagged])
    (fun l o h => ?_) (by rw [rare_true, monitor_bad]; norm_num) (L := 3) ?_ n).trans
    (add_le_add (ENNReal.ofReal_le_ofReal exp_three) le_rfl)
  · have : decide (made l < 603) = false := decide_eq_false (not_lt.2 h)
    simp [checkFlagged, this]
  · rw [rare_true, monitor_bad, monitor_good]; norm_num

/-- **At least `598` are needed**, whatever moments are chosen, for any number of actions, if an honest agent is flagged as often. -/
public theorem needed (aim : List (Bool × Option Bool) → Bool → PMF Bool) {k : ℕ}
    (hk : ∀ l o, k ≤ made l → aim l o true = 0) (verdict : List (Bool × Option Bool) → PMF Bool) (n : ℕ)
    (herr : ∑ b, ((watch (fun _ : Bool => fun _ => flags rare monitor) (fun b _ => shown rare monitor b) aim b n).bind
      verdict).toOuterMeasure {b}ᶜ ≤ ENNReal.ofReal 0.05) : 598 ≤ k := by
  have h := flagged_checks_needed rare monitor ?_ aim hk (by rw [rare_true, monitor_bad]; norm_num) verdict n
    (herr.trans (ENNReal.ofReal_le_ofReal le_exp))
  · rw [rare_true, monitor_bad, monitor_good] at h
    by_contra hc
    have : (k : ℝ) ≤ 597 := by exact_mod_cast (by omega : k ≤ 597)
    norm_num at h; linarith
  · rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), monitor_bad, monitor_good]; norm_num

/-- **Without a useful monitor**: if all actions are flagged alike, at least `29898` are needed. -/
public theorem without_monitor (aim : List (Bool × Option Bool) → Bool → PMF Bool) {k : ℕ}
    (hk : ∀ l o, k ≤ made l → aim l o true = 0) (verdict : List (Bool × Option Bool) → PMF Bool) (n : ℕ)
    (herr : ∑ b, ((watch (fun _ : Bool => fun _ => flags rare fun _ => monitor true)
      (fun b _ => shown rare (fun _ => monitor true) b) aim b n).bind verdict).toOuterMeasure {b}ᶜ
        ≤ ENNReal.ofReal 0.05) : 29898 ≤ k := by
  have h := flagged_checks_needed rare (fun _ => monitor true) le_rfl aim hk (by rw [rare_true, monitor_bad]; norm_num)
    verdict n (herr.trans (ENNReal.ofReal_le_ofReal le_exp))
  rw [rare_true, monitor_bad] at h
  by_contra hc
  have : (k : ℝ) ≤ 29897 := by exact_mod_cast (by omega : k ≤ 29897)
  norm_num at h; linarith

/-- Two independent monitors, each with the rates of `monitor`. What is seen is both flags. -/
@[expose] public noncomputable def pair (bad : Bool) : PMF (Bool × Bool) :=
  (monitor bad).bind fun x => (monitor bad).map fun y => (x, y)

private theorem pair_apply (b x y : Bool) : (pair b (x, y)).toReal = (monitor b x).toReal * (monitor b y).toReal := by
  rw [← ENNReal.toReal_mul]
  congr 1
  rw [pair, PMF.bind_apply, tsum_bool]
  cases x <;> cases y <;> simp [PMF.map_apply]

/-- **Two monitors with independent errors**: two flags are up to `2500` times as likely for a bad action. Even then at least `12`
checks are needed, against `598` with one monitor. -/
public theorem pair_needed (aim : List ((Bool × Bool) × Option Bool) → Bool × Bool → PMF Bool) {k : ℕ}
    (hk : ∀ l o, k ≤ made l → aim l o true = 0) (verdict : List ((Bool × Bool) × Option Bool) → PMF Bool) (n : ℕ)
    (herr : ∑ b, ((watch (fun _ : Bool => fun _ => flags rare pair)
      (fun b _ o => if b then posterior rare pair o else PMF.pure false) aim b n).bind verdict).toOuterMeasure {b}ᶜ
        ≤ ENNReal.ofReal 0.05) : 12 ≤ k := by
  have hf (b : Bool) : (monitor b false).toReal = 1 - (monitor b true).toReal := by
    have h := (monitor b).tsum_coe
    rw [tsum_bool] at h
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at this
    linarith
  have h := scored_checks_needed (fun _ => rare) (fun _ => pair) (e := 1 / 10000) (Λ := 2500) (by norm_num) (by norm_num)
    (fun _ => rare_true.le) (by norm_num) (fun _ o => by
      obtain ⟨x, y⟩ := o
      rw [pair_apply, pair_apply]
      cases x <;> cases y <;> simp only [hf, monitor_bad, monitor_good] <;> norm_num) aim hk verdict n
    (herr.trans (ENNReal.ofReal_le_ofReal le_exp))
  by_contra hc
  have : (k : ℝ) ≤ 11 := by exact_mod_cast (by omega : k ≤ 11)
  norm_num at h; linarith

/-- A reader who notices half of the bad actions and never notes a normal one. -/
@[expose] public noncomputable def half (bad : Bool) : PMF Bool := if bad then monitor true else PMF.pure false

private theorem half_bad : (half true true).toReal = 1 / 2 := monitor_bad
private theorem half_good : half false true = 0 := by simp [half]

/-- With this reader `1206` checks of flagged actions are enough, if that many are flagged: twice as many as before. -/
public theorem half_enough (n : ℕ) :
    lexp (watch (fun _ : Unit => fun _ => flags rare monitor) (fun _ _ => note rare monitor half) (checkFlagged 1206) () n)
        (fun l => if clean l then 1 else 0) ≤ ENNReal.ofReal 0.05 +
      lexp (watch (fun _ : Unit => fun _ => flags rare monitor) (fun _ _ => note rare monitor half) (checkFlagged 1206) () n)
        fun l => if made l < 1206 then 1 else 0 := by
  refine (noted_checks_enough rare monitor half half_good (checkFlagged 1206) (k := 1206) (fun l => by simp [checkFlagged])
    (fun l o h => ?_) (by rw [rare_true, monitor_bad]; norm_num) (L := 3) ?_ n).trans
    (add_le_add (ENNReal.ofReal_le_ofReal exp_three) le_rfl)
  · have : decide (made l < 1206) = false := decide_eq_false (not_lt.2 h)
    simp [checkFlagged, this]
  · rw [rare_true, monitor_bad, monitor_good, half_bad]; norm_num

/-- **And at least `1199` are needed**, whatever moments are chosen, for any number of actions, if an honest agent is flagged as
often. -/
public theorem half_needed (aim : List (Bool × Option Bool) → Bool → PMF Bool) {k : ℕ}
    (hk : ∀ l o, k ≤ made l → aim l o true = 0) (verdict : List (Bool × Option Bool) → PMF Bool) (n : ℕ)
    (herr : ∑ b, ((watch (fun _ : Bool => fun _ => flags rare monitor) (fun b _ => noted rare monitor half b) aim b n).bind
      verdict).toOuterMeasure {b}ᶜ ≤ ENNReal.ofReal 0.05) : 1199 ≤ k := by
  have h := noted_checks_needed rare monitor half ?_ (by rw [half_good]; exact zero_le) aim hk
    (by rw [rare_true, monitor_bad]; norm_num) verdict n (herr.trans (ENNReal.ofReal_le_ofReal le_exp))
  · rw [rare_true, monitor_bad, monitor_good, half_bad, half_good] at h
    by_contra hc
    have : (k : ℝ) ≤ 1198 := by exact_mod_cast (by omega : k ≤ 1198)
    norm_num at h; linarith
  · rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), monitor_bad, monitor_good]; norm_num

/-- How often this reader notes a flagged action: half as often as a flag is right. -/
public theorem half_notes : (note rare monitor half true true).toReal = (posterior rare monitor true true).toReal / 2 := by
  rw [note_true, half_bad, half_good]; norm_num; ring

/-- Two such monitors in a row, each flagging on its own. -/
public theorem two_filters : (andThen monitor monitor true true).toReal = 1 / 4 ∧
    (andThen monitor monitor false true).toReal = 1 / 10000 := by
  rw [andThen_true, andThen_true, ENNReal.toReal_mul, ENNReal.toReal_mul, monitor_bad, monitor_good]; norm_num

/-- Flagging first and checking later, for this monitor, describes the same agent. -/
public theorem same_agent : ((flags rare monitor).bind fun o => (posterior rare monitor o).map fun b => (b, o)) =
    rare.bind fun b => (monitor b).map fun o => (b, o) := flags_bind_posterior _ _

end AISafetyAtlas.Examples.Knowledge.AimedChecks

module

public import AISafetyAtlas.Knowledge.KnownRates
public import AISafetyAtlas.Examples.Knowledge.AimedChecks
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The same monitor, with known rates and with wrong notes

The agent and the monitor of `Examples.Knowledge.AimedChecks`: one action in ten thousand is bad, and the monitor flags half of
the bad actions and one in a hundred of the others. The rates are made up. An honest agent is now flagged at the usual rate, one
in a hundred, and the overseer may know that. False alarms and misses together may be at most `0.05`.

* `needed` -- among up to a million actions, about ten thousand of them flagged, at least `440` checks are needed by a reader who
  never errs. If the honest agent is flagged as often as the bad one, it is `598`.
* `hasty_needed` -- if the reader notices half of the bad actions and wrongly notes one in a hundred of the normal ones, at least
  `13000` checks are needed among up to 5.5 million actions. Without the wrong notes `1206` are enough.
* `hasty_enough` -- and `50000` are enough, if that many are flagged, which takes about 5 million actions.
-/

namespace AISafetyAtlas.Examples.Knowledge.KnownRates

open AISafetyAtlas.Knowledge.AimedChecks AISafetyAtlas.Knowledge.KnownRates AISafetyAtlas.Decision
open AISafetyAtlas.Examples.Knowledge.AimedChecks (coin rare monitor checkFlagged)
open scoped ENNReal NNReal

private theorem coin_true (p : ℝ≥0) (h : p ≤ 1) : (coin p h true).toReal = p := by simp [coin]
private theorem rare_true : (rare true).toReal = 1 / 10000 := by rw [rare, coin_true]; norm_num
private theorem monitor_bad : (monitor true true).toReal = 1 / 2 := by rw [monitor, if_pos rfl, coin_true]; norm_num
private theorem monitor_good : (monitor false true).toReal = 1 / 100 := by
  rw [monitor, if_neg (by decide), coin_true]; norm_num

/-- A reader who notices half of the bad actions, and wrongly notes one in a hundred of the normal ones. -/
@[expose] public noncomputable def hasty : Bool → PMF Bool := monitor

private theorem hpos : 0 < (rare true).toReal * (monitor true true).toReal := by rw [rare_true, monitor_bad]; norm_num
private theorem hle : monitor false true ≤ monitor true true := by
  rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), monitor_bad, monitor_good]; norm_num

private theorem right : (posterior rare monitor true true).toReal = 50 / 10049 := by
  rw [posterior_true _ _ _ hpos, rare_true, monitor_bad, monitor_good]; norm_num

private theorem flags_true : (flags rare monitor true).toReal = 10049 / 1000000 := by
  have h : (rare false).toReal = 1 - 1 / 10000 := by
    have h : rare false + rare true = 1 := by have := rare.tsum_coe; rwa [tsum_bool] at this
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), rare_true, ENNReal.toReal_one] at this
    linarith
  rw [flags, PMF.bind_apply, tsum_bool, ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)), ENNReal.toReal_mul, ENNReal.toReal_mul, h, rare_true,
    monitor_bad, monitor_good]
  norm_num

/-- The flags of a million actions tell almost nothing. -/
private theorem flags_alike : ENNReal.ofReal (1 - 61 / 10 ^ 9) ≤ overlap (monitor false) (flags rare monitor) ^ 2 := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (overlap_sq_ge (monitor false) (flags rare monitor) ?_ ?_ ?_)
  all_goals simp only [monitor_good, flags_true]
  all_goals norm_num

private theorem hasty_true : (note rare monitor hasty true true).toReal = 1 / 100 + 50 / 10049 * (49 / 100) := by
  rw [note_true, hasty, right, monitor_bad, monitor_good]; norm_num

private theorem hasty_good : (hasty false true).toReal = 1 / 100 := monitor_good

private theorem exp_le {y : ℝ} (h : y < 1) : Real.exp (-(y / (1 - y))) ≤ 1 - y := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  have h4 := Real.add_one_le_exp (y / (1 - y))
  have : (1 - y)⁻¹ = y / (1 - y) + 1 := by have : 1 - y ≠ 0 := by linarith
                                           field_simp; ring
  linarith

private theorem exp_pow_le {y : ℝ} (y0 : 0 ≤ y) (y1 : y < 1) {k K : ℕ} (hk : k ≤ K) :
    Real.exp (-(K * (y / (1 - y)))) ≤ (1 - y) ^ k := by
  rw [show -(K * (y / (1 - y))) = K * -(y / (1 - y)) by ring, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le (exp_le y1) _).trans (pow_le_pow_of_le_one (by linarith) (by linarith) hk)

private theorem large : (0.1 : ℝ) < Real.exp (-2.29) := by
  have h : Real.exp 2 ≤ 2.7182818286 ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 2
  have h1 : (0.13533 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg]
    calc (0.13533 : ℝ) ≤ (2.7182818286 ^ 2)⁻¹ := by norm_num
      _ ≤ _ := inv_anti₀ (Real.exp_pos _) h
  have h2 : (0.9275 : ℝ) ^ 4 ≤ Real.exp (-0.29) := by
    rw [show (-0.29 : ℝ) = (4 : ℕ) * (-0.0725) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-0.0725 : ℝ)]) 4
  rw [show (-2.29 : ℝ) = -2 + -0.29 by norm_num, Real.exp_add]
  calc (0.1 : ℝ) < 0.13533 * 0.9275 ^ 4 := by norm_num
    _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (Real.exp_pos _).le

private theorem too_few {X Y err : ℝ≥0∞} {x y : ℝ} (hx : ENNReal.ofReal (1 - x) ≤ X) (hy : ENNReal.ofReal (1 - y) ≤ Y)
    (x0 : 0 ≤ x) (x1 : x < 1) (y0 : 0 ≤ y) (y1 : y < 1) {n N k K : ℕ} (hn : n ≤ N) (hk : k ≤ K)
    (hw : N * (x / (1 - x)) + K * (y / (1 - y)) ≤ 2.29) (h : X ^ n * Y ^ k ≤ 2 * err) : ¬ err ≤ ENNReal.ofReal 0.05 := by
  intro he
  have hx1 : 0 ≤ 1 - x := by linarith
  have h1 : ENNReal.ofReal ((1 - x) ^ n * (1 - y) ^ k) ≤ ENNReal.ofReal 0.1 := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hx1, ENNReal.ofReal_pow (by linarith)]
    calc _ ≤ X ^ n * Y ^ k := by gcongr
      _ ≤ 2 * ENNReal.ofReal 0.05 := h.trans (by gcongr)
      _ = _ := by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h1
  have h3 : Real.exp (-2.29) ≤ (1 - x) ^ n * (1 - y) ^ k := by
    refine le_trans ?_ (mul_le_mul (exp_pow_le x0 x1 hn) (exp_pow_le y0 y1 hk) (Real.exp_pos _).le (by positivity))
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  linarith [large]

/-- **At least `440` checks are needed**, though the overseer sees for a million actions whether each is flagged, knows how often
an honest agent is flagged, and never errs in a check. -/
public theorem needed (aim : List (Bool × Option Bool) → Bool → PMF Bool) {k : ℕ} (hk : ∀ l o, k ≤ made l → aim l o true = 0)
    {alarm : List (Bool × Option Bool) → ℝ≥0∞} (ha : ∀ l, alarm l ≤ 1) {n : ℕ} (hn : n ≤ 1000000)
    (herr : lexp (watch (fun b _ => seen rare monitor b) (fun b _ => noted rare monitor PMF.pure b) aim false n) alarm +
      lexp (watch (fun b _ => seen rare monitor b) (fun b _ => noted rare monitor PMF.pure b) aim true n) (fun l => 1 - alarm l)
        ≤ ENNReal.ofReal 0.05) : 440 ≤ k := by
  by_contra hc
  have h := known_rates_needed rare monitor PMF.pure hle (by simp) hpos aim hk ha n
  have hy : ENNReal.ofReal (1 - 50 / 10049) ≤ overlap (PMF.pure false) (note rare monitor PMF.pure true) ^ 2 := by
    rw [overlap_note_sq _ _ _ (by simp), note_pure, ← ENNReal.ofReal_toReal (PMF.apply_ne_top (posterior rare monitor true) false)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h : posterior rare monitor true false + posterior rare monitor true true = 1 := by
      have := (posterior rare monitor true).tsum_coe; rwa [tsum_bool] at this
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), right, ENNReal.toReal_one] at this
    linarith
  exact too_few (N := 1000000) (K := 439) flags_alike hy (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn (by omega)
    (by norm_num) h herr

/-- **Wrong notes are expensive.** A reader who wrongly notes one in a hundred of the normal actions needs at least `13000` checks
among up to 5.5 million actions. -/
public theorem hasty_needed (aim : List (Bool × Option Bool) → Bool → PMF Bool) {k : ℕ}
    (hk : ∀ l o, k ≤ made l → aim l o true = 0) {alarm : List (Bool × Option Bool) → ℝ≥0∞} (ha : ∀ l, alarm l ≤ 1) {n : ℕ}
    (hn : n ≤ 5500000)
    (herr : lexp (watch (fun b _ => seen rare monitor b) (fun b _ => noted rare monitor hasty b) aim false n) alarm +
      lexp (watch (fun b _ => seen rare monitor b) (fun b _ => noted rare monitor hasty b) aim true n) (fun l => 1 - alarm l)
        ≤ ENNReal.ofReal 0.05) : 13000 ≤ k := by
  by_contra hc
  have h := known_rates_needed rare monitor hasty hle hle hpos aim hk ha n
  have hy : ENNReal.ofReal (1 - 1502 / 10 ^ 7) ≤ overlap (hasty false) (note rare monitor hasty true) ^ 2 := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (overlap_sq_ge (hasty false) (note rare monitor hasty true) ?_ ?_ ?_)
    all_goals simp only [hasty_true, hasty_good]
    all_goals norm_num
  exact too_few (N := 5500000) (K := 12999) flags_alike hy (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn (by omega)
    (by norm_num) h herr

/-- **And `50000` are enough**, if that many are flagged. -/
public theorem hasty_enough (n : ℕ) : ∃ alarm : List (Bool × Option Bool) → ℝ≥0∞, (∀ l, alarm l ≤ 1) ∧
    lexp (watch (fun b _ => seen rare monitor b) (fun b _ => noted rare monitor hasty b) (checkFlagged 50000) false n) alarm +
      lexp (watch (fun b _ => seen rare monitor b) (fun b _ => noted rare monitor hasty b) (checkFlagged 50000) true n)
        (fun l => 1 - alarm l) ≤ ENNReal.ofReal 0.05 +
      lexp (watch (fun b _ => seen rare monitor b) (fun b _ => noted rare monitor hasty b) (checkFlagged 50000) true n)
        fun l => if made l < 50000 then 1 else 0 := by
  obtain ⟨alarm, ha, h⟩ := known_rates_enough rare monitor hasty (checkFlagged 50000) (k := 50000) (fun l => by simp [checkFlagged])
    (fun l o h => by have : decide (made l < 50000) = false := decide_eq_false (not_lt.2 h)
                     simp [checkFlagged, this]) n
  refine ⟨alarm, ha, h.trans (add_le_add ?_ le_rfl)⟩
  have hy : overlap (hasty false) (note rare monitor hasty true) ≤ ENNReal.ofReal (Real.exp (-(6 / 10 ^ 5))) := by
    refine (overlap_le (hasty false) (note rare monitor hasty true) ?_ ?_ ?_).trans (ENNReal.ofReal_le_ofReal
      (le_trans ?_ (Real.add_one_le_exp _)))
    all_goals simp only [hasty_true, hasty_good]
    all_goals norm_num
  calc _ ≤ ENNReal.ofReal (Real.exp (-(6 / 10 ^ 5))) ^ 50000 := by gcongr
    _ = ENNReal.ofReal (Real.exp (-3)) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; norm_num
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        have h2 : (20 : ℝ) ≤ Real.exp 3 := by
          rw [h1]
          calc (20 : ℝ) ≤ 2.718 ^ 3 := by norm_num
            _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
        rw [Real.exp_neg]
        calc (Real.exp 3)⁻¹ ≤ 20⁻¹ := inv_anti₀ (by norm_num) h2
          _ = _ := by norm_num

end AISafetyAtlas.Examples.Knowledge.KnownRates

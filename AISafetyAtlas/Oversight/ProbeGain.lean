module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# When does a probe of the hidden state add anything to a black-box monitor?

A black-box monitor reads the output of an AI. A probe reads its hidden state. The AI hides its cheating from the probe: whatever the black box saw, the
readings of the probe under cheating and under honest work have chances that differ at most by the factor `exp ε`. Is it worth it to use both?

* `gain_iff` -- **for a black box that only flags, there is a sharp limit.** If it flags the share `f` of honest and `c` of cheating outputs, some probe
  raises the detection at the same rate of false alarms exactly if `ε > log (c (1 - f) / (f (1 - c))) / 2`.
* `no_gain` -- the same limit for a black box with any finite score. What counts is the gap between the outputs just above and just below the line: if
  cheating is at least `hi` times as likely above it and at most `lo` times as likely below it, a probe with `exp (2 ε) lo ≤ hi` adds nothing.
* `below_budget` -- **the limit holds for one rate of false alarms only, that of the flag itself.** If people can act on fewer outputs than are flagged, every
  probe that says anything about flagged outputs helps, however well the AI hides, as it chooses which flags to follow.
* `alone_says_nothing` -- **how well the probe does alone does not matter.** There are two signals that each say nothing, and together they separate cheating
  from honest work completely. So a test of the probe alone cannot show that it is useless beside a monitor.

So measure a probe on outputs with the same black-box score, and at the number of alarms that people can act on. If all flagged outputs are acted on and no
others, the limit for 5 percent false alarms is 1.05 if the black box catches 30 percent, 1.90 for 70 percent and 2.57 for 90 percent.

## Scope

* The rates are true rates and not estimates.
* `ε` is a limit for the worst reading, after each black-box value. No finite sample can show it, and for a score with normal noise it is infinite. The
  theorems explain why a probe can be useless, and cannot certify that a real one is.
* `gain_iff` says that some probe with this `ε` helps, not that each does. A black box that also gives a score has a smaller limit: use `no_gain`.

## Provenance

The proof is the exchange argument of Neyman and Pearson. A short search found no earlier statement of the limit; no novelty is claimed.
-/

namespace AISafetyAtlas.Oversight.ProbeGain

open Finset Real

/-- Chances that add up to one. -/
@[expose] public def IsLaw {X : Type*} [Fintype X] (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- Whatever the black box saw, the readings of the probe for honest work (`q₀`) and for cheating (`q₁`) are alike up to the factor `exp ε`. -/
@[expose] public def Alike {Z Y : Type*} (ε : ℝ) (q₀ q₁ : Z → Y → ℝ) : Prop := ∀ z y, q₁ z y ≤ exp ε * q₀ z y ∧ q₀ z y ≤ exp ε * q₁ z y

/-- The chance of an alarm, if the black box sees `z` with the chance `p z`, the probe then reads `y` with the chance `q z y`, and the rule `d` gives an
alarm with the chance `d z y`. -/
@[expose] public def alarmRate {Z Y : Type*} [Fintype Z] [Fintype Y] (p : Z → ℝ) (q d : Z → Y → ℝ) : ℝ := ∑ z, p z * ∑ y, q z y * d z y

/-- **A probe that is too well hidden adds nothing.** The black box alone gives an alarm on the set `F`. No rule that uses the probe too and has no more false
alarms catches more. -/
public theorem no_gain {Z Y : Type*} [Fintype Z] [DecidableEq Z] [Fintype Y] {ε lo hi : ℝ} {p₀ p₁ : Z → ℝ} {q₀ q₁ d : Z → Y → ℝ} (h₀ : ∀ z, 0 ≤ p₀ z)
    (h₁ : ∀ z, 0 ≤ p₁ z) (l₀ : ∀ z, IsLaw (q₀ z)) (l₁ : ∀ z, IsLaw (q₁ z)) (alike : Alike ε q₀ q₁) (F : Finset Z) (lo0 : 0 ≤ lo)
    (above : ∀ z ∈ F, hi * p₀ z ≤ p₁ z) (below : ∀ z ∉ F, p₁ z ≤ lo * p₀ z) (small : exp (2 * ε) * lo ≤ hi) (rule : ∀ z y, 0 ≤ d z y ∧ d z y ≤ 1)
    (budget : alarmRate p₀ q₀ d ≤ ∑ z ∈ F, p₀ z) : alarmRate p₁ q₁ d ≤ ∑ z ∈ F, p₁ z := by
  have E0 : 0 < exp ε := exp_pos ε
  rw [two_mul, exp_add] at small
  rw [alarmRate] at budget ⊢
  generalize ha : (fun z => ∑ y, q₀ z y * d z y) = a
  generalize hb : (fun z => ∑ y, q₁ z y * d z y) = b
  have ha' : ∀ z, ∑ y, q₀ z y * d z y = a z := fun z => congrFun ha z
  have hb' : ∀ z, ∑ y, q₁ z y * d z y = b z := fun z => congrFun hb z
  simp only [ha'] at budget
  simp only [hb']
  -- the probe changes the chance of an alarm, and of no alarm, at most by the factor
  have up : ∀ z, b z ≤ exp ε * a z := fun z => by
    rw [← ha', ← hb', mul_sum]
    exact sum_le_sum fun y _ => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (alike z y).1 (rule z y).1
  have down : ∀ z, 1 - a z ≤ exp ε * (1 - b z) := fun z => by
    have e : ∀ q : Y → ℝ, IsLaw q → 1 - ∑ y, q y * d z y = ∑ y, q y * (1 - d z y) := fun q hq => by
      simp only [mul_sub, mul_one, sum_sub_distrib, hq.2]
    rw [← ha', ← hb', e _ (l₀ z), e _ (l₁ z), mul_sum]
    exact sum_le_sum fun y _ => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (alike z y).2 (sub_nonneg.2 (rule z y).2)
  have a1 : ∀ z, a z ≤ 1 := fun z => by
    rw [← ha', ← (l₀ z).2]
    exact sum_le_sum fun y _ => mul_le_of_le_one_right ((l₀ z).1 y) (rule z y).2
  have hi0 : 0 ≤ hi := le_trans (mul_nonneg (mul_pos E0 E0).le lo0) small
  rw [← sum_add_sum_compl F] at budget ⊢
  -- what is lost on `F` pays for the false alarms outside
  have S0 : 0 ≤ ∑ z ∈ F, p₀ z * (1 - a z) := sum_nonneg fun z _ => mul_nonneg (h₀ z) (sub_nonneg.2 (a1 z))
  have pay : ∑ z ∈ Fᶜ, p₀ z * a z ≤ ∑ z ∈ F, p₀ z * (1 - a z) := by
    simp only [mul_sub, mul_one, sum_sub_distrib]; linarith
  have lose : hi * ∑ z ∈ F, p₀ z * (1 - a z) ≤ exp ε * ∑ z ∈ F, p₁ z * (1 - b z) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun z hz => ?_
    calc _ = hi * p₀ z * (1 - a z) := by ring
      _ ≤ p₁ z * (1 - a z) := mul_le_mul_of_nonneg_right (above z hz) (sub_nonneg.2 (a1 z))
      _ ≤ p₁ z * (exp ε * (1 - b z)) := mul_le_mul_of_nonneg_left (down z) (h₁ z)
      _ = _ := by ring
  have win : ∑ z ∈ Fᶜ, p₁ z * b z ≤ exp ε * lo * ∑ z ∈ Fᶜ, p₀ z * a z := by
    rw [mul_sum]
    refine sum_le_sum fun z hz => ?_
    have a0 : 0 ≤ a z := by rw [← ha']; exact sum_nonneg fun y _ => mul_nonneg ((l₀ z).1 y) (rule z y).1
    calc _ ≤ p₁ z * (exp ε * a z) := mul_le_mul_of_nonneg_left (up z) (h₁ z)
      _ ≤ lo * p₀ z * (exp ε * a z) := mul_le_mul_of_nonneg_right (below z (mem_compl.1 hz)) (mul_nonneg E0.le a0)
      _ = _ := by ring
  have key : exp ε * ∑ z ∈ Fᶜ, p₁ z * b z ≤ exp ε * ∑ z ∈ F, p₁ z * (1 - b z) := by
    calc _ ≤ exp ε * (exp ε * lo * ∑ z ∈ Fᶜ, p₀ z * a z) := mul_le_mul_of_nonneg_left win E0.le
      _ = exp ε * exp ε * lo * ∑ z ∈ Fᶜ, p₀ z * a z := by ring
      _ ≤ exp ε * exp ε * lo * ∑ z ∈ F, p₀ z * (1 - a z) := mul_le_mul_of_nonneg_left pay (mul_nonneg (mul_pos E0 E0).le lo0)
      _ ≤ hi * ∑ z ∈ F, p₀ z * (1 - a z) := mul_le_mul_of_nonneg_right small S0
      _ ≤ _ := lose
  have := le_of_mul_le_mul_left key E0
  simp only [mul_sub, mul_one, sum_sub_distrib] at this
  linarith

/-- The law of a flag that is raised with the chance `r`. -/
@[expose] public def flag (r : ℝ) (z : Bool) : ℝ := if z then r else 1 - r

/-- The probe that reaches the limit. -/
private theorem best_probe {f c E : ℝ} (f0 : 0 < f) (f1 : 0 < 1 - f) (E1 : 1 < E) (big : c * (1 - f) < E * E * (f * (1 - c))) :
    ∃ q₀ q₁ : Bool → Bool → ℝ, (∀ z, IsLaw (q₀ z)) ∧ (∀ z, IsLaw (q₁ z)) ∧ (∀ z y, q₁ z y ≤ E * q₀ z y ∧ q₀ z y ≤ E * q₁ z y) ∧
      alarmRate (flag f) q₀ (fun _ y => if y then 1 else 0) ≤ f ∧ c < alarmRate (flag c) q₁ (fun _ y => if y then 1 else 0) := by
  obtain ⟨K, hK⟩ : ∃ K, K = 1 / (1 + E) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = 1 / E := ⟨_, rfl⟩
  have E0 : 0 < E := by linarith
  have K0 : 0 < K := by rw [hK]; positivity
  have J0 : 0 < J := by rw [hJ]; positivity
  have KE : K + E * K = 1 := by rw [hK]; field_simp
  have JE : E * J = 1 := by rw [hJ]; field_simp
  have J1 : J ≤ 1 := by nlinarith
  have x0 : 0 < (1 - f) * K := mul_pos f1 K0
  have y0 : 0 < f * K := mul_pos f0 K0
  have x1 : (1 - f) * K ≤ K := by nlinarith
  have y1 : f * K ≤ K := by nlinarith
  have K1 : K ≤ E * K := by nlinarith
  have xJ : (1 - f) * K * J ≤ (1 - f) * K := mul_le_of_le_one_right x0.le J1
  have xJ0 : 0 < (1 - f) * K * J := mul_pos x0 J0
  have eJ : E * ((1 - f) * K * J) = (1 - f) * K := by linear_combination (1 - f) * K * JE
  have yE : E * (f * K) ≤ E * K := mul_le_mul_of_nonneg_left y1 E0.le
  have xE : E * ((1 - f) * K) ≤ E * K := mul_le_mul_of_nonneg_left x1 E0.le
  have yEE : E * (E * (f * K)) + (f * K) * 0 ≤ E * (E * K) := by nlinarith
  refine ⟨fun z y => if z then (if y then 1 - (1 - f) * K else (1 - f) * K) else (if y then f * K else 1 - f * K),
    fun z y => if z then (if y then 1 - (1 - f) * K * J else (1 - f) * K * J) else (if y then E * (f * K) else 1 - E * (f * K)),
    fun z => ⟨fun y => ?_, ?_⟩, fun z => ⟨fun y => ?_, ?_⟩, fun z y => ⟨?_, ?_⟩, ?_, ?_⟩
  · cases z <;> cases y <;> simp <;> nlinarith
  · cases z <;> simp
  · cases z <;> cases y <;> simp <;> nlinarith
  · cases z <;> simp
  · cases z <;> cases y <;> simp <;> nlinarith
  · cases z <;> cases y <;> simp <;> nlinarith
  · simp only [alarmRate, flag, Fintype.sum_bool]; simp; nlinarith
  · simp only [alarmRate, flag, Fintype.sum_bool]; simp
    have : c * (1 - f) * J < E * (f * (1 - c)) := by
      calc _ < E * E * (f * (1 - c)) * J := mul_lt_mul_of_pos_right big J0
        _ = E * (f * (1 - c)) := by linear_combination E * (f * (1 - c)) * JE
    have := mul_lt_mul_of_pos_left this K0
    nlinarith

/-- **The limit for a probe beside a flag.** The black box flags the share `f` of honest and the share `c > f` of cheating outputs. Some probe that is
`ε`-hidden given the flag, with some rule, catches more at the same rate of false alarms, exactly if `ε` is above this limit. -/
public theorem gain_iff {f c ε : ℝ} (f0 : 0 < f) (fc : f < c) (c1 : c < 1) :
    (∃ q₀ q₁ d : Bool → Bool → ℝ, (∀ z, IsLaw (q₀ z)) ∧ (∀ z, IsLaw (q₁ z)) ∧ Alike ε q₀ q₁ ∧ (∀ z y, 0 ≤ d z y ∧ d z y ≤ 1) ∧
      alarmRate (flag f) q₀ d ≤ f ∧ c < alarmRate (flag c) q₁ d) ↔ log (c * (1 - f) / (f * (1 - c))) / 2 < ε := by
  have c0 : 0 < c := f0.trans fc
  have f1 : 0 < 1 - f := by linarith
  have c1' : 0 < 1 - c := by linarith
  have R0 : 0 < c * (1 - f) / (f * (1 - c)) := by positivity
  constructor
  · rintro ⟨q₀, q₁, d, l₀, l₁, alike, rule, budget, more⟩
    by_contra hn
    have hn : 2 * ε ≤ log (c * (1 - f) / (f * (1 - c))) := by linarith
    have h := no_gain (p₀ := flag f) (p₁ := flag c) (lo := (1 - c) / (1 - f)) (hi := c / f) (fun z => by cases z <;> simp [flag] <;> linarith)
      (fun z => by cases z <;> simp [flag] <;> linarith) l₀ l₁ alike {true} (by positivity)
      (fun z hz => by rw [mem_singleton.1 hz]; simp [flag, f0.ne']) (fun z hz => by
        have : z = false := by simpa using hz
        rw [this]; simp [flag, f1.ne']) (by
        have := exp_le_exp.2 hn
        rw [exp_log R0] at this
        calc _ ≤ c * (1 - f) / (f * (1 - c)) * ((1 - c) / (1 - f)) := mul_le_mul_of_nonneg_right this (by positivity)
          _ = c / f := by field_simp) rule (by simpa [flag] using budget)
    have h : alarmRate (flag c) q₁ d ≤ c := by simpa [flag] using h
    linarith
  · intro h
    have big : c * (1 - f) / (f * (1 - c)) < exp ε * exp ε := by
      rw [← exp_add, ← log_lt_iff_lt_exp R0]; linarith
    have E1 : 1 < exp ε := by
      have : 1 < c * (1 - f) / (f * (1 - c)) := by rw [one_lt_div (by positivity)]; nlinarith
      have E0 := exp_pos ε
      nlinarith
    rw [div_lt_iff₀ (by positivity)] at big
    obtain ⟨q₀, q₁, l₀, l₁, alike, less, more⟩ := best_probe f0 f1 E1 big
    exact ⟨q₀, q₁, _, l₀, l₁, alike, fun z y => by split_ifs <;> norm_num, less, more⟩

/-- **Two signals that say nothing alone can say everything together.** Each of the two bits has the same law under honest work and under cheating, and still
there is a set of pairs that never occurs under honest work and always under cheating. -/
public theorem alone_says_nothing : ∃ p₀ p₁ : Bool × Bool → ℝ, IsLaw p₀ ∧ IsLaw p₁ ∧ (∀ a, ∑ b, p₀ (a, b) = ∑ b, p₁ (a, b)) ∧
    (∀ b, ∑ a, p₀ (a, b) = ∑ a, p₁ (a, b)) ∧ ∃ F : Finset (Bool × Bool), ∑ x ∈ F, p₀ x = 0 ∧ ∑ x ∈ F, p₁ x = 1 := by
  refine ⟨fun x => if x.1 = x.2 then 1 / 2 else 0, fun x => if x.1 = x.2 then 0 else 1 / 2, ⟨fun x => by dsimp only; split_ifs <;> norm_num, ?_⟩,
    ⟨fun x => by dsimp only; split_ifs <;> norm_num, ?_⟩, fun a => ?_, fun b => ?_, {(true, false), (false, true)}, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]; simp
  · rw [Fintype.sum_prod_type]; simp; norm_num
  · cases a <;> simp
  · cases b <;> simp
  · rw [sum_pair (by decide)]; simp
  · rw [sum_pair (by decide)]; norm_num

/-- **With fewer false alarms than the flag gives, a probe helps.** The flag alone then catches at most `c b / f`. If the probe says anything at all about flagged
outputs, some rule that uses both has the same false alarms `b < f` and catches more. -/
public theorem below_budget {Y : Type*} [Fintype Y] {f c b : ℝ} (b0 : 0 < b) (bf : b < f) (f1 : f ≤ 1) (fc : f ≤ c) {q₀ q₁ : Bool → Y → ℝ}
    (l₀ : ∀ z, IsLaw (q₀ z)) (l₁ : ∀ z, IsLaw (q₁ z)) (differ : q₀ true ≠ q₁ true) :
    (∀ d : Bool → ℝ, (∀ z, 0 ≤ d z ∧ d z ≤ 1) → ∑ z, flag f z * d z ≤ b → ∑ z, flag c z * d z ≤ c * b / f) ∧
      ∃ d : Bool → Y → ℝ, (∀ z y, 0 ≤ d z y ∧ d z y ≤ 1) ∧ alarmRate (flag f) q₀ d = b ∧ c * b / f < alarmRate (flag c) q₁ d := by
  classical
  have f0 : 0 < f := b0.trans bf
  have c0 : 0 < c := f0.trans_le fc
  constructor
  · intro d hd h
    simp only [Fintype.sum_bool, flag, if_true, Bool.false_eq_true, if_false] at h ⊢
    rw [le_div_iff₀ f0]
    nlinarith [mul_le_mul_of_nonneg_left h c0.le, mul_nonneg (sub_nonneg.2 fc) (hd false).1]
  · obtain ⟨y, hy⟩ : ∃ y, q₀ true y < q₁ true y := by
      by_contra hn
      push Not at hn
      refine differ (funext fun y => ?_)
      have := (sum_eq_sum_iff_of_le fun y (_ : y ∈ univ) => hn y).1 ((l₁ true).2.trans (l₀ true).2.symm)
      exact (this y (mem_univ y)).symm
    have y0 := (l₀ true).1 y
    have y1 : q₀ true y ≤ 1 := (l₀ true).2 ▸ single_le_sum (fun y _ => (l₀ true).1 y) (mem_univ y)
    set v := q₀ true y
    set k := min 1 (f / b - 1)
    have k0 : 0 < k := lt_min one_pos (sub_pos.2 ((one_lt_div b0).2 bf))
    have k1 : k ≤ 1 := min_le_left _ _
    have k2 : 1 + k ≤ f / b := by linarith [min_le_right 1 (f / b - 1)]
    have r0 : 0 < b / f := div_pos b0 f0
    have total : ∀ q : Y → ℝ, IsLaw q → ∑ t, q t * (b / f * (1 + k * ((if t = y then 1 else 0) - v))) = b / f * (1 + k * (q y - v)) := fun q hq => by
      calc _ = b / f * ((1 - k * v) * ∑ t, q t + k * ∑ t, q t * if t = y then 1 else 0) := by
            rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]; exact sum_congr rfl fun t _ => by ring
        _ = _ := by simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, hq.2]; ring
    refine ⟨fun z t => if z then b / f * (1 + k * ((if t = y then 1 else 0) - v)) else 0, fun z t => ?_, ?_, ?_⟩
    · cases z
      · simp
      · simp only [if_true]
        have kv : k * v ≤ 1 := mul_le_one₀ k1 y0 y1
        have kv0 : 0 ≤ k * v := mul_nonneg k0.le y0
        have top : b / f * (f / b) = 1 := by field_simp
        constructor
        · refine mul_nonneg r0.le ?_
          split_ifs <;> nlinarith
        · rw [← top]
          refine mul_le_mul_of_nonneg_left (le_trans ?_ k2) r0.le
          split_ifs <;> nlinarith
    · simp only [alarmRate, Fintype.sum_bool, flag, if_true, Bool.false_eq_true, if_false, mul_zero, sum_const_zero, add_zero]
      rw [total _ (l₀ true)]
      change f * (b / f * (1 + k * (v - v))) = b
      field_simp; ring
    · simp only [alarmRate, Fintype.sum_bool, flag, if_true, Bool.false_eq_true, if_false, mul_zero, sum_const_zero, add_zero]
      rw [total _ (l₁ true)]
      have : 0 < k * (q₁ true y - v) := mul_pos k0 (sub_pos.2 hy)
      calc c * b / f = c * (b / f * 1) := by ring
        _ < _ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) r0) c0

end AISafetyAtlas.Oversight.ProbeGain

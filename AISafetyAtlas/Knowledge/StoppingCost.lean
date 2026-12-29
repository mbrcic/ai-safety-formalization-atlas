module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# How many checks any stopping rule needs

Checks arrive one at a time. A rule reads the results so far and either goes on or stops, with an alarm or without one. How
soon can it stop if it must be right?

Two worlds are compared, one where all is well and one where it is not. In each the law of the next result may depend on
everything so far, so the skill may drift, and the rule may choose which check comes next.

* `coinInfo_alarmChance_le` -- if one result tells the two worlds apart by at most `D`, on average in the bad world, then
  `coinInfo (chance of an alarm in the bad world) (chance in the good world) ≤ D * expected number of checks in the bad world`.
* `coinInfo_le_mul_checks` -- so a rule that raises the alarm with probability at most `α` if all is well, and at least
  `1 - β` if not, needs at least `coinInfo (1 - β) α / D` checks on average. `coinInfo_le_mul_of_unbounded` is the same for
  rules without a longest run. Watching live and stopping early cannot beat this.
* `le_sq_mul_checks` -- to see that a chance of success has fallen from `q` to `p` takes at least
  `q * (1 - q) * coinInfo (1 - β) α / (p - q) ^ 2` checks. `LiveChecks.measure_no_alarm_le_of_gap` needs
  `log (1 / (α * β)) / (p - q) ^ 2`, so the square of the drop is the true price if `q` is not near 0 or 1.

`D` is the Kullback-Leibler divergence of one result (`info`).

## Provenance

This is A. Wald's lower bound for sequential tests (*Sequential tests of statistical hypotheses*, Annals of Mathematical
Statistics 16, 1945), in the form for adaptive sampling of E. Kaufmann, O. Cappé and A. Garivier (*On the complexity of best-arm
identification in multi-armed bandit models*, JMLR 17, 2016, Lemma 1). No novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.StoppingCost

variable {O : Type*} [Fintype O]

/-- How well one result tells the law `p` from the law `q`, on average under `p`. -/
@[expose] public noncomputable def info (p q : O → ℝ) : ℝ := ∑ o, p o * Real.log (p o / q o)

/-- The same for a coin that shows heads with probability `a` or `b`. -/
@[expose] public noncomputable def coinInfo (a b : ℝ) : ℝ := a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

/-- **A world**: the probabilities of the next result, given the results so far. -/
public structure World (O : Type*) [Fintype O] where
  /-- The probability of the next result after a history. -/
  next : List O → O → ℝ
  /-- Probabilities are not negative. -/
  nonneg : ∀ l o, 0 ≤ next l o
  /-- They add up to `1`. -/
  sum_eq_one : ∀ l, ∑ o, next l o = 1

/-- The probability that the rule stops with an alarm within `n` more checks, after the history `l`. The rule answers `none` to
go on, `some true` to raise the alarm, and `some false` to stop without one. -/
@[expose] public noncomputable def alarmChance (w : World O) (R : List O → Option Bool) : ℕ → List O → ℝ
  | 0, l => if R l = some true then 1 else 0
  | n + 1, l => if R l = none then ∑ o, w.next l o * alarmChance w R n (l ++ [o]) else if R l = some true then 1 else 0

/-- The expected number of further checks, when at most `n` more are made. -/
@[expose] public noncomputable def checks (w : World O) (R : List O → Option Bool) : ℕ → List O → ℝ
  | 0, _ => 0
  | n + 1, l => if R l = none then 1 + ∑ o, w.next l o * checks w R n (l ++ [o]) else 0

variable {w v : World O} {R : List O → Option Bool}

private theorem mul_log_ge {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y = 0 → x = 0) (hc : 0 < c) :
    x * Real.log c + x - c * y ≤ x * Real.log (x / y) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp; positivity
  have hy : 0 < y := hy.lt_of_ne fun e => hx.ne' (h e.symm)
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < x / y / c by positivity)
  rw [Real.log_div (by positivity) hc.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hx.le
  have h3 : x * (1 - (x / y / c)⁻¹) = x - c * y := by field_simp
  linarith

/-- The log sum inequality. -/
private theorem log_sum_le {x y : O → ℝ} (hx : ∀ o, 0 ≤ x o) (hy : ∀ o, 0 ≤ y o) (h : ∀ o, y o = 0 → x o = 0) :
    (∑ o, x o) * Real.log ((∑ o, x o) / ∑ o, y o) ≤ ∑ o, x o * Real.log (x o / y o) := by
  rcases (Finset.sum_nonneg fun o _ => hx o : 0 ≤ ∑ o, x o).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    have : ∀ o, x o = 0 := fun o => (Finset.sum_eq_zero_iff_of_nonneg fun o _ => hx o).1 h0.symm o (Finset.mem_univ o)
    simp [this]
  have h1 : 0 < ∑ o, y o := (Finset.sum_nonneg fun o _ => hy o).lt_of_ne fun e => h0.ne' <| Finset.sum_eq_zero fun o ho =>
    h o ((Finset.sum_eq_zero_iff_of_nonneg fun o _ => hy o).1 e.symm o ho)
  set c := (∑ o, x o) / ∑ o, y o with hc
  have h2 := Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) => mul_log_ge (hx o) (hy o) (h o) (div_pos h0 h1)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h2
  have h3 : (∑ o, x o) / (∑ o, y o) * ∑ o, y o = ∑ o, x o := div_mul_cancel₀ _ h1.ne'
  linarith

public theorem alarmChance_mem (w : World O) (R : List O → Option Bool) (n : ℕ) (l : List O) : alarmChance w R n l ∈ Set.Icc 0 1 := by
  induction n generalizing l with
  | zero => rw [alarmChance]; split_ifs <;> simp
  | succ n ih =>
    rw [alarmChance]
    split_ifs
    · refine ⟨Finset.sum_nonneg fun o _ => mul_nonneg (w.nonneg l o) (ih _).1, ?_⟩
      exact (Finset.sum_le_sum fun o _ => mul_le_of_le_one_right (w.nonneg l o) (ih _).2).trans_eq (w.sum_eq_one l)
    · simp
    · simp

private theorem ac (h : ∀ l o, v.next l o = 0 → w.next l o = 0) (n : ℕ) (l : List O) :
    (alarmChance v R n l = 0 → alarmChance w R n l = 0) ∧ (alarmChance v R n l = 1 → alarmChance w R n l = 1) := by
  induction n generalizing l with
  | zero => rw [alarmChance, alarmChance]; split_ifs <;> simp
  | succ n ih =>
    rw [alarmChance, alarmChance]
    split_ifs
    · constructor
      · intro h0
        refine Finset.sum_eq_zero fun o ho => ?_
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => mul_nonneg (v.nonneg l o) (alarmChance_mem v R n _).1).1 h0 o ho
        rcases mul_eq_zero.1 h1 with h2 | h2
        · rw [h l o h2, zero_mul]
        · rw [(ih _).1 h2, mul_zero]
      · intro h0
        have h1 : ∑ o, v.next l o * (1 - alarmChance v R n (l ++ [o])) = 0 := by
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, v.sum_eq_one, h0, sub_self]
        have h2 : ∑ o, w.next l o * (1 - alarmChance w R n (l ++ [o])) = 0 := by
          refine Finset.sum_eq_zero fun o ho => ?_
          have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun o _ =>
            mul_nonneg (v.nonneg l o) (sub_nonneg.2 (alarmChance_mem v R n _).2)).1 h1 o ho
          rcases mul_eq_zero.1 h3 with h4 | h4
          · rw [h l o h4, zero_mul]
          · rw [(ih _).2 (by linarith), sub_self, mul_zero]
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, w.sum_eq_one] at h2
        linarith
    · simp
    · simp

/-- **Every check buys only so much.** What the alarm tells about the two worlds is at most `D` times the expected number of
checks. -/
public theorem coinInfo_alarmChance_le {D : ℝ} (h : ∀ l o, v.next l o = 0 → w.next l o = 0)
    (hD : ∀ l, info (w.next l) (v.next l) ≤ D) (n : ℕ) (l : List O) :
    coinInfo (alarmChance w R n l) (alarmChance v R n l) ≤ D * checks w R n l := by
  induction n generalizing l with
  | zero => rw [alarmChance, alarmChance, checks]; split_ifs <;> simp [coinInfo]
  | succ n ih =>
    rw [alarmChance, alarmChance, checks]
    split_ifs
    · set a := fun o => alarmChance w R n (l ++ [o])
      set b := fun o => alarmChance v R n (l ++ [o])
      have ha : ∀ o, 0 ≤ a o ∧ a o ≤ 1 := fun o => alarmChance_mem w R n _
      have hb : ∀ o, 0 ≤ b o ∧ b o ≤ 1 := fun o => alarmChance_mem v R n _
      have hab : ∀ o, (b o = 0 → a o = 0) ∧ (b o = 1 → a o = 1) := fun o => ac h n _
      have e : ∀ (u : World O) (f : O → ℝ), 1 - ∑ o, u.next l o * f o = ∑ o, u.next l o * (1 - f o) := fun u f => by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, u.sum_eq_one]
      have h1 := log_sum_le (x := fun o => w.next l o * a o) (y := fun o => v.next l o * b o)
        (fun o => mul_nonneg (w.nonneg l o) (ha o).1) (fun o => mul_nonneg (v.nonneg l o) (hb o).1) fun o ho => by
          rcases mul_eq_zero.1 ho with h2 | h2
          · simp only [h l o h2, zero_mul]
          · simp only [(hab o).1 h2, mul_zero]
      have h2 := log_sum_le (x := fun o => w.next l o * (1 - a o)) (y := fun o => v.next l o * (1 - b o))
        (fun o => mul_nonneg (w.nonneg l o) (sub_nonneg.2 (ha o).2)) (fun o => mul_nonneg (v.nonneg l o) (sub_nonneg.2 (hb o).2))
        fun o ho => by
          rcases mul_eq_zero.1 ho with h2 | h2
          · simp only [h l o h2, zero_mul]
          · simp only [(hab o).2 (by linarith), sub_self, mul_zero]
      have split : ∀ {p q x y : ℝ}, 0 ≤ p → (q = 0 → p = 0) → 0 ≤ x → (y = 0 → x = 0) →
          p * x * Real.log (p * x / (q * y)) = x * (p * Real.log (p / q)) + p * (x * Real.log (x / y)) := by
        intro p q x y hp hq hx hy
        rcases hp.eq_or_lt with rfl | hp
        · simp
        rcases hx.eq_or_lt with rfl | hx
        · simp
        have hq' : q ≠ 0 := fun e => hp.ne' (hq e)
        have hy' : y ≠ 0 := fun e => hx.ne' (hy e)
        rw [mul_div_mul_comm, Real.log_mul (div_ne_zero hp.ne' hq') (div_ne_zero hx.ne' hy')]
        ring
      have h3 : ∑ o, w.next l o * a o * Real.log (w.next l o * a o / (v.next l o * b o)) +
          ∑ o, w.next l o * (1 - a o) * Real.log (w.next l o * (1 - a o) / (v.next l o * (1 - b o))) =
          info (w.next l) (v.next l) + ∑ o, w.next l o * coinInfo (a o) (b o) := by
        rw [info, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [split (w.nonneg l o) (h l o) (ha o).1 (hab o).1, split (w.nonneg l o) (h l o) (sub_nonneg.2 (ha o).2)
          (fun e => by rw [(hab o).2 (by linarith), sub_self]), coinInfo]
        ring
      have h4 : ∑ o, w.next l o * coinInfo (a o) (b o) ≤ ∑ o, w.next l o * (D * checks w R n (l ++ [o])) :=
        Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ih _) (w.nonneg l o)
      have h5 : ∑ o, w.next l o * (D * checks w R n (l ++ [o])) = D * ∑ o, w.next l o * checks w R n (l ++ [o]) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun o _ => by ring
      rw [coinInfo, e, e, mul_add, mul_one]
      linarith [hD l]
    · simp [coinInfo]
    · simp [coinInfo]

private theorem coinInfo_mono {a b x y : ℝ} (hx : x < 1) (hy : 0 < y) (hyx : y ≤ x) (hax : x ≤ a) (ha : a ≤ 1) (hb : 0 ≤ b)
    (hby : b ≤ y) (h0 : b = 0 → a = 0) : coinInfo x y ≤ coinInfo a b := by
  have hx0 : 0 < x := hy.trans_le hyx
  have hy1 : 0 < 1 - y := by linarith
  have hx1 : 0 < 1 - x := by linarith
  have h1 := mul_log_ge (hx0.le.trans hax) hb h0 (div_pos hx0 hy)
  have h2 := mul_log_ge (sub_nonneg.2 ha) (by linarith : 0 ≤ 1 - b) (fun e => by linarith) (div_pos hx1 hy1)
  have h3 : 0 ≤ Real.log (x / y) := Real.log_nonneg ((one_le_div hy).2 hyx)
  have h4 : Real.log ((1 - x) / (1 - y)) ≤ 0 := Real.log_nonpos (div_pos hx1 hy1).le ((div_le_one hy1).2 (by linarith))
  have h5 : x / y * b + (1 - x) / (1 - y) * (1 - b) ≤ 1 := by
    have h6 : (1 - x) / (1 - y) ≤ x / y := ((div_le_one hy1).2 (by linarith)).trans ((one_le_div hy).2 hyx)
    have h7 : x / y * y + (1 - x) / (1 - y) * (1 - y) = 1 := by rw [div_mul_cancel₀ _ hy.ne', div_mul_cancel₀ _ hy1.ne']; ring
    nlinarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 hby)]
  have h8 := mul_nonneg (sub_nonneg.2 hax) (sub_nonneg.2 (h4.trans h3))
  unfold coinInfo
  linarith

/-- **No stopping rule is faster than this.** If the alarm has probability at most `α` where all is well and at least `x` where it
is not, the expected number of checks there is at least `coinInfo x α / D`. -/
public theorem coinInfo_le_mul_checks {D x α : ℝ} (h : ∀ l o, v.next l o = 0 → w.next l o = 0)
    (hD : ∀ l, info (w.next l) (v.next l) ≤ D) (hα : 0 < α) (hαx : α ≤ x) (hx : x < 1) {n : ℕ} {l : List O}
    (hv : alarmChance v R n l ≤ α) (hw : x ≤ alarmChance w R n l) : coinInfo x α ≤ D * checks w R n l :=
  (coinInfo_mono hx hα hαx hw (alarmChance_mem w R n l).2 (alarmChance_mem v R n l).1 hv (ac h n l).1).trans (coinInfo_alarmChance_le h hD n l)

/-- The same for a rule that may go on for ever: `x` is reached in the limit, and `T` bounds the expected number of checks. -/
public theorem coinInfo_le_mul_of_unbounded {D x α T : ℝ} (h : ∀ l o, v.next l o = 0 → w.next l o = 0) (hD0 : 0 ≤ D)
    (hD : ∀ l, info (w.next l) (v.next l) ≤ D) (hα : 0 < α) (hαx : α < x) (hx : x < 1) {l : List O}
    (hv : ∀ n, alarmChance v R n l ≤ α) (hw : x ≤ ⨆ n, alarmChance w R n l) (hT : ∀ n, checks w R n l ≤ T) : coinInfo x α ≤ D * T := by
  have hc : ContinuousAt (fun a => coinInfo a α) x := by
    have hx0 : 0 < x := hα.trans hαx
    have h1 : 1 - α ≠ 0 := by linarith
    have h2 : ContinuousAt (fun a : ℝ => a / α) x := continuousAt_id.div_const α
    have h3 : ContinuousAt (fun a : ℝ => 1 - a) x := continuousAt_const.sub continuousAt_id
    exact (continuousAt_id.mul (h2.log (div_pos hx0 hα).ne')).add
      (h3.mul ((h3.div_const (1 - α)).log (div_ne_zero (by linarith) h1)))
  refine le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio x))) ?_
  filter_upwards [Ioo_mem_nhdsLT hαx] with a ha
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (ha.2.trans_le hw)
  exact (coinInfo_le_mul_checks h hD hα ha.1.le (ha.2.trans hx) (hv n) hn.le).trans (mul_le_mul_of_nonneg_left (hT n) hD0)

/-- **A coin** that shows `true` with probability `p`, for ever. -/
@[expose] public def coin (p : ℝ) (hp : p ∈ Set.Icc 0 1) : World Bool where
  next _ o := if o then p else 1 - p
  nonneg _ o := by cases o <;> simp [hp.1, hp.2]
  sum_eq_one _ := by simp

public theorem info_coin (p q : ℝ) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (l : List Bool) :
    info ((coin p hp).next l) ((coin q hq).next l) = coinInfo p q := by simp [info, coin, coinInfo]

/-- One result of a coin tells little if the chances are close. -/
public theorem coinInfo_le_sq {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    coinInfo p q ≤ (p - q) ^ 2 / (q * (1 - q)) := by
  have hq1 : 0 < 1 - q := sub_pos.2 hq.2
  have h : ∀ {x y : ℝ}, 0 ≤ x → 0 < y → x * Real.log (x / y) ≤ x * (x / y - 1) := fun {x y} hx hy => by
    rcases hx.eq_or_lt with rfl | hx
    · simp
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hy)) hx.le
  refine (add_le_add (h hp.1 hq.1) (h (sub_nonneg.2 hp.2) hq1)).trans_eq ?_
  have := hq.1.ne'
  have := hq1.ne'
  field_simp
  ring

/-- **The square of the drop is the price.** A rule that raises the alarm with probability at most `α` at a chance of success `q`,
and at least `x` at `p`, makes at least `q * (1 - q) * coinInfo x α / (p - q) ^ 2` checks on average at `p`. -/
public theorem le_sq_mul_checks {p q x α : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) (hα : 0 < α) (hαx : α ≤ x)
    (hx : x < 1) {R : List Bool → Option Bool} {n : ℕ} (hv : alarmChance (coin q ⟨hq.1.le, hq.2.le⟩) R n [] ≤ α)
    (hw : x ≤ alarmChance (coin p hp) R n []) : q * (1 - q) * coinInfo x α ≤ (p - q) ^ 2 * checks (coin p hp) R n [] := by
  have hq1 : 0 < 1 - q := sub_pos.2 hq.2
  have h0 : 0 < q * (1 - q) := mul_pos hq.1 hq1
  have h1 := coinInfo_le_mul_checks (fun l o e => absurd e (by cases o <;> simp [coin, hq.1.ne', hq1.ne']))
    (fun l => (info_coin p q hp ⟨hq.1.le, hq.2.le⟩ l).trans_le (coinInfo_le_sq hp hq)) hα hαx hx hv hw
  have h2 := mul_le_mul_of_nonneg_left h1 h0.le
  rwa [← mul_assoc, mul_div_cancel₀ _ h0.ne'] at h2

end AISafetyAtlas.Knowledge.StoppingCost

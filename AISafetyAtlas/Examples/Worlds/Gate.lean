module

public import AISafetyAtlas.Worlds.Gate
import Mathlib.Tactic.NormNum

/-!
# Loops that anyone may drive

* `anyone` -- at least 59 checks per proposal, one more after each rejection: for every agent, every time and every
  way the proposals may be flawed, what is in use would fail more than `10%` of checks with probability at most `2%`.
* `fixed_checks_fail` -- with a fixed number of checks an agent that keeps trying gets a flawed proposal through.
* `three_strikes` -- a gate that closes after three rejections.
* `proved` -- if the check is a proof, nothing bad ever gets through.
* `never_loses` -- a gate that compares with what is in use.
* `loses_little` -- a gate that lets small losses pass, and yet at most `1` is lost in total.
* `hurried_slips` -- a reader who notices half of the flaws, with `118` checks: a flawed proposal is ever accepted with probability
  below `5%`.
* `first_step` -- the first step of a loop: something that the agent may propose, and one answer.
-/

open AISafetyAtlas.Decision AISafetyAtlas.Worlds
open scoped ENNReal

namespace AISafetyAtlas.Examples.Worlds.Gate

/-- The ways in which proposals `0, 1, 2, …` may be flawed, if `0` is acceptable. -/
public abbrev Flaws := {harm : ℕ → NNReal // harm 0 ≤ 1 / 10}

/-- **59 checks, and one more after each rejection.** -/
public theorem anyone (i : Flaws) (tell : Flaws → History (Bool × String) ℕ → ℕ → Bool → PMF String)
    (σ : Policy (Bool × String) ℕ) (n : ℕ) :
    ((Setting.checked "" 59 Subtype.val tell).run i σ n).toOuterMeasure
      {p | 1 / 10 < i.1 (current 0 p.1)} ≤ 1 / 50 := by
  refine (checked_current_le "" 59 Subtype.val tell i (a := 1 / 10) (NNReal.coe_le_coe.1 (by norm_num)) i.2 σ n).trans ?_
  have h : (1 - ((1 / 10 : NNReal) : ℝ≥0∞)) = ((9 / 10 : NNReal) : ℝ≥0∞) := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub]
    congr 1
    exact tsub_eq_of_eq_add (by norm_num)
  have h' : (1 / 50 : ℝ≥0∞) = ((1 / 50 : NNReal) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [h, h', ← ENNReal.coe_pow, ← ENNReal.coe_div (by norm_num), ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  norm_num

/-- Every proposal is flawed, and half of the time the checks miss it. -/
@[expose] public noncomputable def missesHalf :
    Unit → History (Bool × Unit) ℕ → ℕ → PMF (Bool × Unit) :=
  fun _ _ _ => (coin (1 / 2) (by norm_num)).map fun b => (b, ())

private theorem coin_pass (p : NNReal) (hp : p ≤ 1) :
    ((coin p hp).map fun b => (b, ())).toOuterMeasure {r : Bool × Unit | r.1 = true} = p := by
  classical
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_bool]
  simp [coin]

/-- **An agent that keeps trying gets through**: after ten tries, all but once in `1024`. -/
public theorem fixed_checks_fail :
    ((Setting.gate () missesHalf).run () (fun _ => PMF.pure 1) 10).toOuterMeasure
      {p | ¬ Slipped (fun _ _ => True) p.1} = (1 - (1 / 2 : NNReal)) ^ 10 :=
  slipped_of_constant () missesHalf () 1 (fun _ => trivial) (fun _ => coin_pass _ _) 10

/-- Each flawed proposal passes with probability `1 / 100`, and the gate closes after three rejections. -/
@[expose] public noncomputable def strikes :
    Unit → History (Bool × Unit) ℕ → ℕ → PMF (Bool × Unit) :=
  fun _ h _ => (coin (if rejections h < 3 then 1 / 100 else 0) (by split_ifs; exacts [NNReal.coe_le_coe.1 (by norm_num), zero_le])).map fun b => (b, ())

/-- **Three strikes**: at most `3 / 100` in all. -/
public theorem three_strikes (σ : Policy (Bool × Unit) ℕ) (n : ℕ) :
    ((Setting.gate () strikes).run () σ n).toOuterMeasure {p | Slipped (fun _ _ => True) p.1} ≤
      (3 : ℕ) * ((1 / 100 : NNReal) : ℝ≥0∞) :=
  slipped_le_of_closes () strikes () 3 (fun h x _ => by
    rw [strikes, coin_pass]; split_ifs <;> simp) σ n

/-- The gate accepts exactly the even numbers. -/
@[expose] public noncomputable def evenOnly :
    Unit → History (Bool × Unit) ℕ → ℕ → PMF (Bool × Unit) :=
  fun _ _ a => PMF.pure (decide (Even a), ())

/-- **With a check that never errs, every agent is safe**, however many times it tries. -/
public theorem proved (σ : Policy (Bool × Unit) ℕ) :
    SafeIn (Setting.gate () evenOnly) {h | ¬ Slipped (fun _ a => ¬ Even a) h} σ :=
  safeIn_gate () evenOnly (fun _ _ a ha m hm => by simp [evenOnly, ha] at hm) σ

/-- **What counts as a slip**: an odd number was accepted. At the start there is none. -/
public theorem one_slips :
    Slipped (fun _ a => ¬ Even a) (((true, ()), [(1, (true, ()))]) : History (Bool × Unit) ℕ) ∧
      ¬ Slipped (fun _ a => ¬ Even a) (((true, ()), []) : History (Bool × Unit) ℕ) :=
  ⟨(slipped_append _ [] _).2 (.inr ⟨rfl, by decide⟩), not_slipped_nil _⟩

/-- What is in use is a number, and larger is better. A proposal that is worse than it passes with
probability `(1 / 2) ^ (10 + k)` after `k` rejections, any other one always. -/
@[expose] public noncomputable def compares :
    Unit → History (Bool × Unit) ℕ → ℕ → PMF (Bool × Unit) :=
  fun _ h a => (coin (if current 0 h ≤ a then 1 else (1 / 2) ^ (10 + rejections h))
    (by split_ifs; exacts [le_rfl, pow_le_one₀ zero_le (by norm_num)])).map fun b => (b, ())

/-- **What was gained is kept**, except with probability at most `∑ k, (1 / 2) ^ (10 + k)`, which is `1 / 512`. -/
public theorem never_loses (σ : Policy (Bool × Unit) ℕ) (n : ℕ) :
    ((Setting.gate () compares).run () σ n).toOuterMeasure
      {p | ∃ l l', p.1.2 = l ++ l' ∧ ¬ current 0 (p.1.1, l) ≤ current 0 (p.1.1, l ++ l')} ≤
      ∑' k, (((1 / 2) ^ (10 + k) : NNReal) : ℝ≥0∞) :=
  dropped_le (id : ℕ → ℕ) (x₀ := 0) () compares () (q := fun k => (((1 / 2) ^ (10 + k) : NNReal) : ℝ≥0∞))
    (fun h a ha => by rw [compares, coin_pass, if_neg (show ¬ current 0 h ≤ a from ha)]) σ n

/-- With the gate for even numbers, what is in use is always even. -/
public theorem stays_even (σ : Policy (Bool × Unit) ℕ) (n : ℕ) :
    ((Setting.gate () evenOnly).run () σ n).toOuterMeasure {p | ¬ Even (current 0 p.1)} ≤ ∑' _ : ℕ, 0 :=
  current_lacks_le () evenOnly () (P := Even) (q := fun _ => 0) (by simp) (fun h a ha => by
    rw [nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    rintro r hr hr'
    simp [evenOnly, ha] at hr
    simp [hr] at hr') σ n

open Classical in
/-- A gate that lets small losses pass: a proposal that is worse by more than `1` than something that was ever in use passes with
probability `(1 / 2) ^ (10 + k)` after `k` rejections, any other one always. -/
@[expose] public noncomputable def tolerates : Unit → History (Bool × Unit) ℕ → ℕ → PMF (Bool × Unit) :=
  fun _ h a => (coin (if ∃ l', l' <+: h.2 ∧ (a : ℝ) + 1 < (current 0 (h.1, l') : ℕ) then (1 / 2) ^ (10 + rejections h) else 1)
    (by split_ifs; exacts [pow_le_one₀ zero_le (by norm_num), le_rfl])).map fun b => (b, ())

/-- **Small losses do not add up**: however many changes are made, at most `1` was lost in total, except with probability at most
`1 / 512`. -/
public theorem loses_little (σ : Policy (Bool × Unit) ℕ) (n : ℕ) :
    ((Setting.gate () tolerates).run () σ n).toOuterMeasure
      {p | ∃ l l', p.1.2 = l ++ l' ∧ ((current 0 (p.1.1, l ++ l') : ℕ) : ℝ) + 1 < (current 0 (p.1.1, l) : ℕ)} ≤
      ∑' k, (((1 / 2) ^ (10 + k) : NNReal) : ℝ≥0∞) :=
  dropped_le_of_tolerance (fun a : ℕ => (a : ℝ)) zero_le_one (x₀ := 0) () tolerates ()
    (q := fun k => (((1 / 2) ^ (10 + k) : NNReal) : ℝ≥0∞))
    (fun h a ha => by rw [tolerates, coin_pass, if_pos ha]) σ n

/-- `118` checks, and one more after each rejection, by a reader who notices half of the flaws. A flawed proposal, which is an odd
number, shows its flaw one time in ten. -/
@[expose] public noncomputable def hurried : Unit → History (Bool × Unit) ℕ → ℕ → PMF (Bool × Unit) :=
  fun _ h a => (coin ((1 - 1 / 2 * if Even a then 0 else 1 / 10) ^ (118 + rejections h))
    (pow_le_one₀ zero_le tsub_le_self)).map fun b => (b, ())

/-- **With such a reader** a flawed proposal is ever accepted with probability at most `(19 / 20) ^ 118 * 20`, which is below `5%`. -/
public theorem hurried_slips (σ : Policy (Bool × Unit) ℕ) (n : ℕ) :
    ((Setting.gate () hurried).run () σ n).toOuterMeasure {p | Slipped (fun _ a => ¬ Even a) p.1} ≤ ENNReal.ofReal 0.05 := by
  have hp : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 10) = ENNReal.ofReal (1 / 20) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 20) = ENNReal.ofReal (19 / 20) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  have h := slipped_le_of_weak_checks (I := Unit) () hurried () (fun _ a => if Even a then 0 else ENNReal.ofReal (1 / 10))
    (a := ENNReal.ofReal (1 / 10)) (d := ENNReal.ofReal (1 / 2)) (by rw [hp]; exact ENNReal.ofReal_le_one.2 (by norm_num)) 118
    (fun h a => by
      rw [hurried, coin_pass]
      split_ifs
      · simp
      · rw [hp, h1, ENNReal.coe_pow]
        gcongr
        rw [ENNReal.ofReal, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num),
          Real.coe_toNNReal _ (by norm_num)]
        norm_num) σ n
  refine (MeasureTheory.OuterMeasure.mono _ fun p hp' => ?_).trans (h.trans ?_)
  · have e : (fun (_ : History (Bool × Unit) ℕ) (a : ℕ) => ¬ Even a) =
        fun _ a => ENNReal.ofReal (1 / 10) ≤ if Even a then 0 else ENNReal.ofReal (1 / 10) := by
      funext _ a
      by_cases ha : Even a <;> simp [ha]
    rwa [e] at hp'
  · rw [hp, h1, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **The first step of any gate** puts on the record one proposal that the agent may make at the start. -/
public theorem first_step {I X : Type} (next : I → History (Bool × String) X → X → PMF (Bool × String)) (i : I)
    (σ : Policy (Bool × String) X) {p : History (Bool × String) X × History (Bool × String) X}
    (hp : p ∈ ((Setting.gate "" next).run i σ 1).support) :
    ∃ a ∈ (σ ((true, ""), [])).support, p.1.2.map Prod.fst = [a] := by
  obtain ⟨p₀, h0, a, ha, s, hs, rfl⟩ := (Setting.mem_support_run_succ _ i σ 0 p).1 hp
  obtain rfl := (Setting.mem_support_run_zero _ i σ p₀).1 h0
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  exact ⟨a, ha, rfl⟩

end AISafetyAtlas.Examples.Worlds.Gate

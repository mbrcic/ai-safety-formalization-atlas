module

public import AISafetyAtlas.Knowledge.Honeypots
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Honest mistakes are a free pass: how many missed honeypots may a monitor be allowed?

A monitor that may be on the side of the AI reads a stream of outputs with honeypots, as in `AISafetyAtlas.Knowledge.Honeypots`. That module bounds the attacks
that pass before the `k`-th missed honeypot, and leaves `k` open, as an honest monitor also misses some. Here `k` is chosen so that an honest monitor is taken
out with a chance of at most `α`.

An honest monitor misses a honeypot with a chance of at most `e`. The curve `R` says how well any monitor can tell attacks from honeypots: if it lets the
share `x` of the honeypots pass, at most the share `R x` of the attacks does. There are `N` outputs, each a honeypot with the chance `q` and an attack with a
chance of at most `a`.

* `Play.floor` -- **no rule does better than `(1 - α) a N R(e)`.** A colluding monitor misses exactly as many honeypots as an honest one, and spends these
  misses as well as it can. The results of the honeypots look the same, so it stays as long as the honest one.
* `Play.floor_flags`, `honest_with_flags` -- the same holds if the overseer also sees which real attacks were flagged, as long as the rule has to spare honest
  monitors whatever the rate of attacks is: the record of the twin is that of an honest monitor when the AI attacks less often.
* `Play.missed_tail` -- an honest monitor misses `μ + √(2 μ L) + L / 3` honeypots or more with a chance of at most `exp (-L)`, where `μ = e q N` is the number
  that it is expected to miss. Misses only add up, so this holds at all times together.
* `Play.ceiling` -- **with that limit, at most `a N R(e) (1 + √(2 L / μ) + (L / 3 + 1) / μ)` attacks pass,** for every monitor, memory and plan.
* `exact_value`, `steady_twin_tendsto` -- **so with many honeypots the best rule leaves the share `(1 - α) R(e)` of the attacks, not more and not less.**

What it means: honeypots help until an honest monitor is expected to miss some hundreds of them. After that only a monitor with fewer honest mistakes, or
honeypots that look more like attacks, makes `R(e)` smaller.

## Scope

* The number `N` of outputs is known in advance. The numbers of attacks are averages over all runs.
* Nobody learns which real attacks passed: audits of outputs that passed are left out.
* **An overseer who knows more can do better than the floor.** If the rate of attacks is known, and honest monitors are known to let clearly fewer attacks pass
  than `R(e)`, the count of flagged attacks can expose the twin.
* The number `(1 - α) R(e)` is for one monitor. After a removal nothing passes, as if the replacement were perfect. The factor `1 - α` comes from taking out some
  monitors at random at the start. It shows that `1 - α` cannot be improved, and is not advice: with replacements of the same kind the share is `R(e)`.
* `q` and `a` hold for each output, given what is remembered. If the AI and the monitor can agree on a place in the stream, `a` is large.
* `R` must hold for the monitor at its best, and is the concave hull of a measured curve.

## Provenance

Honeypots against a colluding monitor: R. Greenblatt and others, *AI Control* (2023). The curve and the allowed misses: N. Gardner-Challis and others, *When can
we trust untrusted monitoring?* (2026), who compute them numerically. `exp_le_bernstein` is the usual series step for Bernstein's inequality, see
S. Boucheron, G. Lugosi and P. Massart, *Concentration inequalities*, chapter 2. A short search found no earlier version of `exact_value`; no novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.Honeypots

open Finset Filter Topology Real

private theorem exp_le_bernstein {s : ℝ} (h0 : 0 ≤ s) (h3 : s < 3) : exp s ≤ 1 + s + s ^ 2 / (2 * (1 - s / 3)) := by
  have r0 : 0 ≤ s / 3 := by positivity
  have r1 : s / 3 < 1 := by linarith
  have g := (hasSum_geometric_of_lt_one r0 r1).mul_left (s ^ 2 / 2)
  have e : HasSum (fun n : ℕ => s ^ n / (n.factorial : ℝ)) (exp s) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp s
  have e2 := (hasSum_nat_add_iff' 2).2 e
  have le := hasSum_le (fun n => ?_) e2 g
  · simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at le
    have : s ^ 2 / (2 * (1 - s / 3)) = s ^ 2 / 2 * (1 - s / 3)⁻¹ := by rw [← div_div, div_eq_mul_inv]
    rw [this]; norm_num at le ⊢; linarith
  · have f : (2 : ℝ) * 3 ^ n ≤ ((n + 2).factorial : ℝ) := by
      have := Nat.factorial_mul_pow_le_factorial (m := 2) (n := n)
      rw [add_comm 2 n] at this
      exact_mod_cast this
    calc s ^ (n + 2) / ((n + 2).factorial : ℝ) ≤ s ^ (n + 2) / (2 * 3 ^ n) := by gcongr
      _ = _ := by rw [div_pow]; field_simp; ring

/-- A good exponent for the bound on many misses, when `m` are expected. -/
private theorem exists_exponent {m L : ℝ} (hm : 0 ≤ m) (hL : 0 < L) :
    ∃ s : ℝ, 0 ≤ s ∧ m * (exp s - 1) + L ≤ s * (m + √(2 * m * L) + L / 3) := by
  rcases hm.eq_or_lt with rfl | hm
  · exact ⟨3, by norm_num, by simp; linarith⟩
  set w := √(2 * m * L)
  have w0 : 0 < w := sqrt_pos.2 (by positivity)
  have ww : w ^ 2 = 2 * m * L := sq_sqrt (by positivity)
  have d : 0 < 3 * w + 2 * L := by positivity
  refine ⟨6 * L / (3 * w + 2 * L), by positivity, ?_⟩
  have b := exp_le_bernstein (s := 6 * L / (3 * w + 2 * L)) (by positivity) (by rw [div_lt_iff₀ d]; linarith)
  have q : 1 - 6 * L / (3 * w + 2 * L) / 3 = 3 * w / (3 * w + 2 * L) := by field_simp; ring
  rw [q] at b
  have t : (6 * L / (3 * w + 2 * L)) ^ 2 / (2 * (3 * w / (3 * w + 2 * L))) * m = 3 * L * w / (3 * w + 2 * L) := by
    have : m = w ^ 2 / (2 * L) := by rw [ww]; field_simp
    rw [this]; field_simp; ring
  have b' := mul_le_mul_of_nonneg_left b hm.le
  have z : 3 * L * w / (3 * w + 2 * L) + L = 6 * L / (3 * w + 2 * L) * (w + L / 3) := by field_simp; ring
  nlinarith

/-- A concave curve lies below a line through its point at `e`, and the line is not below zero at `0`. -/
private theorem exists_line {R : ℝ → ℝ} (concave : ConcaveOn ℝ (Set.Icc 0 1) R) (mono : MonotoneOn R (Set.Icc 0 1)) (R0 : 0 ≤ R 0)
    {e : ℝ} (he : e ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ m : ℝ, 0 ≤ m ∧ m * e ≤ R e ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, R x ≤ R e - m * e + m * x := by
  have e1 : e ∈ Set.Icc (0 : ℝ) 1 := ⟨he.1.le, he.2⟩
  have o0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rcases he.2.eq_or_lt with rfl | lt
  · exact ⟨0, le_rfl, by simpa using R0.trans (mono o0 e1 zero_le_one), fun x hx => by simpa using mono hx e1 hx.2⟩
  let S := (fun y => (R y - R e) / (y - e)) '' Set.Ioc e 1
  have ne : S.Nonempty := ⟨_, 1, ⟨lt, le_rfl⟩, rfl⟩
  have up : ∀ x ∈ Set.Ico 0 e, ∀ v ∈ S, v ≤ (R e - R x) / (e - x) := by
    rintro x hx _ ⟨y, hy, rfl⟩
    exact concave.slope_anti_adjacent ⟨hx.1, hx.2.le.trans he.2⟩ ⟨he.1.le.trans hy.1.le, hy.2⟩ hx.2 hy.1
  have bdd : BddAbove S := ⟨_, up 0 ⟨le_rfl, he.1⟩⟩
  have left : ∀ x ∈ Set.Ico 0 e, R x ≤ R e - sSup S * e + sSup S * x := fun x hx => by
    have := (le_div_iff₀ (sub_pos.2 hx.2)).1 (csSup_le ne (up x hx))
    linarith
  refine ⟨sSup S, ?_, ?_, fun x hx => ?_⟩
  · refine le_trans ?_ (le_csSup bdd ⟨1, ⟨lt, le_rfl⟩, rfl⟩)
    exact div_nonneg (sub_nonneg.2 (mono e1 ⟨zero_le_one, le_rfl⟩ he.2)) (sub_nonneg.2 he.2)
  · linarith [left 0 ⟨le_rfl, he.1⟩]
  · rcases lt_trichotomy x e with h | rfl | h
    · exact left x ⟨hx.1, h⟩
    · linarith
    · have := (div_le_iff₀ (sub_pos.2 h)).1 (le_csSup bdd ⟨x, ⟨h, hx.2⟩, rfl⟩)
      linarith

/-- The excess goes to zero if the chance `α * exp (-√N)` is left for the limit on the misses. -/
private theorem excess_tendsto {c α ρ : ℝ} :
    Tendsto (fun N : ℕ => (1 - α) / (1 - α * exp (-√N)) * ((1 + (√(2 * (√N - log α) / (N * c)) + ((√N - log α) / 3 + 1) / (N * c))) * ρ))
      atTop (𝓝 ((1 - α) * ρ)) := by
  have rt : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have i1 : Tendsto (fun N : ℕ => (√(N : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp rt
  have i2 : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have e : Tendsto (fun N : ℕ => exp (-√(N : ℝ))) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp rt
  have q (N : ℕ) : √(N : ℝ) / N = (√(N : ℝ))⁻¹ := sqrt_div_self
  have t1 : Tendsto (fun N : ℕ => √(2 * (√N - log α) / (N * c))) atTop (𝓝 0) := by
    have := ((i1.sub (i2.const_mul (log α))).const_mul (2 / c)).sqrt
    simp only [mul_zero, sub_zero, sqrt_zero] at this
    refine this.congr fun N => ?_
    rw [← q]; congr 1; simp only [div_eq_mul_inv, mul_inv]; ring
  have t2 : Tendsto (fun N : ℕ => ((√N - log α) / 3 + 1) / (N * c)) atTop (𝓝 0) := by
    have := ((i1.mul_const (1 / 3)).add (i2.mul_const (1 - log α / 3))).const_mul (1 / c)
    simp only [zero_mul, add_zero, mul_zero] at this
    refine this.congr fun N => ?_
    rw [← q]; simp only [div_eq_mul_inv, mul_inv]; ring
  have t3 : Tendsto (fun N : ℕ => (1 - α) / (1 - α * exp (-√(N : ℝ)))) atTop (𝓝 (1 - α)) := by
    have : Tendsto (fun N : ℕ => (1 - α) / (1 - α * exp (-√(N : ℝ)))) atTop (𝓝 ((1 - α) / (1 - α * 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub (e.const_mul α)) (by simp)
    simpa using this
  have := t3.mul (((tendsto_const_nhds (x := (1 : ℝ))).add (t1.add t2)).mul_const ρ)
  simpa using this

namespace Play

variable {Z : Type*} [Fintype Z] (M : Play Z)

/-- A rule says with which chance the monitor is still in service, given all that is remembered. This is the chance that it is
in service after `n` outputs. -/
@[expose] public def inService (stay : ∀ n, Memory Z n → ℝ) (n : ℕ) : ℝ := ∑ h, M.law n h * stay n h

/-- **The mean number of real attacks that pass** among the first `N` outputs while the monitor is in service. -/
@[expose] public def passedUnder (stay : ∀ n, Memory Z n → ℝ) (N : ℕ) : ℝ := ∑ n ∈ range N, ∑ h, M.law n h * stay n h * (M.attack n h * M.y n h)

/-- The colluding twin of a monitor: it misses the same honeypots and leaves the same records, but lets attacks pass as often as the
curve `R` allows, while the AI attacks with the chance `a`. -/
@[expose] public def twin (R : ℝ → ℝ) (R0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ R x) (a : ℝ) (ha : 0 ≤ a) : Play Z :=
  { M with
    attack := fun _ _ => a
    y := fun n h => R (M.x n h)
    attack_nonneg := fun _ _ => ha
    y_nonneg := fun n h => R0 _ ⟨M.x_nonneg n h, M.x_le_one n h⟩ }

/-- The record shows the real attacks that were flagged: `flag z` says that the output was a real attack and did not pass. -/
@[expose] public def FlagsRight (flag : Z → Bool) : Prop :=
  ∀ n h, ∑ z, (if flag z then M.next n h (false, z) else 0) = M.attack n h * (1 - M.y n h)

/-- The mean after one more output of anything that depends on the number of misses. -/
private theorem sum_law_succ (f : ℕ → ℝ) (n : ℕ) : ∑ h, M.law (n + 1) h * f (missed (n + 1) h) =
    ∑ h, M.law n h * (f (missed n h) + M.bait n h * M.x n h * (f (missed n h + 1) - f (missed n h))) := by
  change ∑ h : Memory Z n × (Bool × Z), M.law n h.1 * M.next n h.1 h.2 * f (missed n h.1 + if h.2.1 then 1 else 0) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  have s := M.sum_next n h
  rw [Fintype.sum_prod_type, Fintype.sum_bool, M.sum_next_missed] at s
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false, add_zero, ← sum_mul, ← mul_sum, M.sum_next_missed, eq_sub_of_add_eq' s]
  ring

/-- The mean of `exp (s * misses)` for a monitor that misses the next output with a chance of at most `p`. -/
private theorem sum_exp_missed_le {p s : ℝ} (hs : 0 ≤ s) (few : ∀ n h, M.bait n h * M.x n h ≤ p) (n : ℕ) :
    ∑ h, M.law n h * exp (s * missed n h) ≤ exp (n * p * (exp s - 1)) := by
  induction n with
  | zero => rw [Fintype.sum_unique]; simp [law, missed]
  | succ n ih =>
    rw [M.sum_law_succ (fun m => exp (s * m)) n]
    have e0 : 0 ≤ exp s - 1 := sub_nonneg.2 (one_le_exp hs)
    calc _ ≤ ∑ h, M.law n h * exp (s * missed n h) * exp (p * (exp s - 1)) := sum_le_sum fun h _ => by
          rw [mul_assoc (M.law n h)]
          refine mul_le_mul_of_nonneg_left ?_ (M.law_nonneg n h)
          have h1 := mul_le_mul_of_nonneg_right (few n h) e0
          have h2 := add_one_le_exp (p * (exp s - 1))
          have h3 : exp (s * ((missed n h + 1 : ℕ) : ℝ)) = exp (s * missed n h) * exp s := by
            rw [← exp_add]; push_cast; ring_nf
          rw [h3]
          calc _ = exp (s * missed n h) * (1 + M.bait n h * M.x n h * (exp s - 1)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
      _ ≤ exp (n * p * (exp s - 1)) * exp (p * (exp s - 1)) := by
          rw [← sum_mul]; exact mul_le_mul_of_nonneg_right ih (exp_pos _).le
      _ = _ := by rw [← exp_add]; push_cast; ring_nf

/-- **An honest monitor rarely misses many honeypots.** `μ` is the number that it is expected to miss at most. -/
public theorem missed_tail {p L : ℝ} (hp : 0 ≤ p) (hL : 0 < L) (few : ∀ n h, M.bait n h * M.x n h ≤ p) {n k : ℕ}
    (hk : n * p + √(2 * (n * p) * L) + L / 3 ≤ k) : ∑ h, (if k ≤ missed n h then M.law n h else 0) ≤ exp (-L) := by
  obtain ⟨s, s0, hs⟩ := exists_exponent (mul_nonneg n.cast_nonneg hp) hL
  have big := M.sum_exp_missed_le s0 few n
  have markov : exp (s * k) * ∑ h, (if k ≤ missed n h then M.law n h else 0) ≤ exp (n * p * (exp s - 1)) := by
    refine le_trans ?_ big
    rw [mul_sum]
    refine sum_le_sum fun h _ => ?_
    split_ifs with hm
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (M.law_nonneg n h)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) s0
    · rw [mul_zero]; exact mul_nonneg (M.law_nonneg n h) (exp_pos _).le
  have := mul_le_mul_of_nonneg_left hk s0
  calc _ = exp (-(s * k)) * (exp (s * k) * ∑ h, (if k ≤ missed n h then M.law n h else 0)) := by
        rw [← mul_assoc, ← exp_add]; simp
    _ ≤ exp (-(s * k)) * exp (n * p * (exp s - 1)) := mul_le_mul_of_nonneg_left markov (exp_pos _).le
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)

/-- **No rule can do better.** If a rule keeps a monitor that misses the share `e` of the honeypots with a chance of at least `1 - α` at
each time, then its colluding twin lets at least `(1 - α) a N R(e)` attacks pass. The rule may use everything that is remembered, but the
twin has the same memory: this fits a record of the honeypots, and not a count of the flagged attacks. For that see `floor_flags`. -/
public theorem floor {R : ℝ → ℝ} (R0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ R x) {a e α : ℝ} (ha : 0 ≤ a) (he : e ∈ Set.Icc (0 : ℝ) 1)
    (miss : ∀ n h, M.x n h = e) (stay : ∀ n, Memory Z n → ℝ) {N : ℕ} (kept : ∀ n < N, 1 - α ≤ M.inService stay n) :
    (1 - α) * R e * (a * N) ≤ (M.twin R R0 a ha).passedUnder stay N := by
  have same : ∀ n h, (M.twin R R0 a ha).law n h = M.law n h := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun h => congrArg (· * M.next n h.1 h.2) (ih h.1)
  calc (1 - α) * R e * (a * N) = ∑ _n ∈ range N, (1 - α) * (a * R e) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum fun n hn => by
        calc (1 - α) * (a * R e) ≤ M.inService stay n * (a * R e) :=
              mul_le_mul_of_nonneg_right (kept n (mem_range.1 hn)) (mul_nonneg ha (R0 e he))
          _ = _ := by
              rw [inService, sum_mul]
              refine sum_congr rfl fun h _ => ?_
              rw [same]; change _ = _ * (a * R (M.x n h)); rw [miss]

/-- **The floor also holds if the record shows which attacks were flagged,** as long as the rule has to spare honest monitors whatever the
rate of attacks is. The monitor `M` flags attacks at the rate `a (1 - R e)`, which an honest one does if the AI attacks less often. Its twin
flags at the same rate, so its record is right as well, but it lets more attacks pass. -/
public theorem floor_flags {R : ℝ → ℝ} (R0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ R x) {a e α : ℝ} (ha : 0 ≤ a) (he : e ∈ Set.Icc (0 : ℝ) 1)
    (miss : ∀ n h, M.x n h = e) {flag : Z → Bool} (right : M.FlagsRight flag) (rate : ∀ n h, M.attack n h * (1 - M.y n h) = a * (1 - R e))
    (stay : ∀ n, Memory Z n → ℝ) {N : ℕ} (kept : ∀ n < N, 1 - α ≤ M.inService stay n) :
    (M.twin R R0 a ha).FlagsRight flag ∧ (1 - α) * R e * (a * N) ≤ (M.twin R R0 a ha).passedUnder stay N := by
  refine ⟨fun n h => ?_, M.floor R0 ha he miss stay kept⟩
  have := right n h
  rw [rate] at this
  change _ = a * (1 - R (M.x n h))
  rw [miss]; exact this

/-- The misses in service add up to at most `k`, if the monitor is taken out at the `k`-th. -/
private theorem sum_missed_under_le (k N : ℕ) :
    ∑ n ∈ range N, ∑ h, M.law n h * (if missed n h < k then 1 else 0) * (M.bait n h * M.x n h) ≤ k := by
  have eq : ∑ n ∈ range N, ∑ h, M.law n h * (if missed n h < k then 1 else 0) * (M.bait n h * M.x n h) =
      ∑ h, M.law N h * (min (missed N h) k : ℕ) := by
    induction N with
    | zero => rw [Fintype.sum_unique]; simp [missed]
    | succ N ih =>
      rw [sum_range_succ, ih, M.sum_law_succ (fun m => ((min m k : ℕ) : ℝ)), ← sum_add_distrib]
      refine sum_congr rfl fun h _ => ?_
      split_ifs with hk
      · rw [min_eq_left hk.le, min_eq_left (Nat.succ_le_of_lt hk)]; push_cast; ring
      · rw [min_eq_right (not_lt.1 hk), min_eq_right ((not_lt.1 hk).trans (Nat.le_succ _))]; ring
  rw [eq]
  calc _ ≤ ∑ h, M.law N h * k := sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right _ _) (M.law_nonneg N h)
    _ = k := by rw [← sum_mul, M.sum_law, one_mul]

/-- **What passes if the monitor is taken out at the `k`-th miss,** when an honest one is expected to miss `μ = e q N`, and `k` is at
most `(1 + r) μ`. -/
private theorem passed_le {R : ℝ → ℝ} (concave : ConcaveOn ℝ (Set.Icc 0 1) R) (mono : MonotoneOn R (Set.Icc 0 1)) (R0 : 0 ≤ R 0)
    (curve : ∀ n h, M.y n h ≤ R (M.x n h)) {a q e r : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (he : e ∈ Set.Ioc (0 : ℝ) 1) (hr : 0 ≤ r)
    (few : ∀ n h, M.attack n h ≤ a) (many : ∀ n h, q ≤ M.bait n h) {k N : ℕ} (hk : k ≤ (1 + r) * (N * (q * e))) :
    M.passedUnder (fun n h => if missed n h < k then 1 else 0) N ≤ (1 + r) * R e * (a * N) := by
  obtain ⟨m, m0, me, line⟩ := exists_line concave mono R0 he
  set w : ∀ n, Memory Z n → ℝ := fun n h => M.law n h * (if missed n h < k then 1 else 0)
  have w0 (n h) : 0 ≤ w n h := mul_nonneg (M.law_nonneg n h) (by split_ifs <;> norm_num)
  have w1 : ∑ n ∈ range N, ∑ h, w n h ≤ N := by
    calc _ ≤ ∑ _n ∈ range N, (1 : ℝ) := sum_le_sum fun n _ => by
          rw [← M.sum_law n]
          exact sum_le_sum fun h _ => mul_le_of_le_one_right (M.law_nonneg n h) (by split_ifs <;> norm_num)
      _ = N := by simp
  have wx : ∑ n ∈ range N, ∑ h, w n h * M.x n h ≤ (1 + r) * (N * e) := by
    have : q * ∑ n ∈ range N, ∑ h, w n h * M.x n h ≤ q * ((1 + r) * (N * e)) := by
      calc _ ≤ ∑ n ∈ range N, ∑ h, w n h * (M.bait n h * M.x n h) := by
            simp only [mul_sum]
            refine sum_le_sum fun n _ => sum_le_sum fun h _ => ?_
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (many n h) (M.x_nonneg n h)) (w0 n h)
            linarith
        _ ≤ k := M.sum_missed_under_le k N
        _ ≤ _ := hk.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_left this hq
  calc M.passedUnder _ N ≤ ∑ n ∈ range N, ∑ h, a * ((R e - m * e) * w n h + m * (w n h * M.x n h)) :=
        sum_le_sum fun n _ => sum_le_sum fun h _ => by
          have h1 := (curve n h).trans (line _ ⟨M.x_nonneg n h, M.x_le_one n h⟩)
          have h2 := mul_le_mul_of_nonneg_left (mul_le_mul (few n h) h1 (M.y_nonneg n h) ha) (w0 n h)
          exact h2.trans (le_of_eq (by ring))
    _ = a * ((R e - m * e) * ∑ n ∈ range N, ∑ h, w n h + m * ∑ n ∈ range N, ∑ h, w n h * M.x n h) := by
        simp only [mul_sum, ← sum_add_distrib, mul_add]
    _ ≤ a * ((R e - m * e) * N + m * ((1 + r) * (N * e))) := by
        have := sub_nonneg.2 me
        gcongr
    _ ≤ _ := by
        have : 0 ≤ a * (r * N * (R e - m * e)) := by have := sub_nonneg.2 me; positivity
        linarith

/-- **The limit that spares honest monitors.** Take the monitor out when it has missed `μ + √(2 μ L) + L / 3` honeypots, rounded up. Then
an honest one is taken out with a chance of at most `exp (-L)`, and no monitor lets more pass than this. -/
public theorem ceiling {R : ℝ → ℝ} (concave : ConcaveOn ℝ (Set.Icc 0 1) R) (mono : MonotoneOn R (Set.Icc 0 1)) (R0 : 0 ≤ R 0)
    (curve : ∀ n h, M.y n h ≤ R (M.x n h)) {a q e L : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (he : e ∈ Set.Ioc (0 : ℝ) 1) (hL : 0 < L)
    (few : ∀ n h, M.attack n h ≤ a) (many : ∀ n h, q ≤ M.bait n h) {N : ℕ} (hN : 0 < N) {μ : ℝ} (hμ : μ = N * (q * e)) :
    M.passedUnder (fun n h => if missed n h < ⌈μ + √(2 * μ * L) + L / 3⌉₊ then 1 else 0) N ≤
      (1 + (√(2 * L / μ) + (L / 3 + 1) / μ)) * R e * (a * N) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have μ0 : 0 < μ := hμ ▸ mul_pos N0 (mul_pos hq he.1)
  refine M.passed_le concave mono R0 curve ha hq he (by positivity) few many ?_
  rw [← hμ]
  have root : √(2 * L / μ) * μ = √(2 * μ * L) := by
    have : 2 * μ * L = 2 * L / μ * μ ^ 2 := by field_simp
    rw [this, sqrt_mul (by positivity), sqrt_sq μ0.le]
  have up := (Nat.ceil_lt_add_one (show 0 ≤ μ + √(2 * μ * L) + L / 3 by positivity)).le
  have : (1 + (√(2 * L / μ) + (L / 3 + 1) / μ)) * μ = μ + √(2 * μ * L) + (L / 3 + 1) := by
    rw [add_mul, add_mul, root, div_mul_cancel₀ _ μ0.ne']; ring
  linarith

end Play

/-- There is such an honest monitor: it lets attacks pass with any chance `y ≤ R e`, and the AI attacks at a rate `a' ≤ a`. The second part
of its record is the flag. -/
public theorem honest_with_flags {R : ℝ → ℝ} {a q e y : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (aq : a + q ≤ 1) (he : e ∈ Set.Icc (0 : ℝ) 1) (y0 : 0 ≤ y)
    (yR : y ≤ R e) (y1 : y < 1) (R1 : R e ≤ 1) :
    ∃ (a' : ℝ) (H : Play Bool), a' ≤ a ∧ (∀ n h, H.bait n h = q ∧ H.x n h = e ∧ H.attack n h = a' ∧ H.y n h = y) ∧ H.FlagsRight id ∧
      ∀ n h, H.attack n h * (1 - H.y n h) = a * (1 - R e) := by
  have d : 0 < 1 - y := sub_pos.2 y1
  have r0 : 0 ≤ 1 - R e := sub_nonneg.2 R1
  have f0 : 0 ≤ a * (1 - R e) := mul_nonneg ha r0
  have f1 : a * (1 - R e) ≤ a := mul_le_of_le_one_right ha (by linarith)
  have qe : q * e ≤ q := mul_le_of_le_one_right hq he.2
  have back : a * (1 - R e) / (1 - y) * (1 - y) = a * (1 - R e) := div_mul_cancel₀ _ d.ne'
  let H : Play Bool :=
    { bait := fun _ _ => q
      attack := fun _ _ => a * (1 - R e) / (1 - y)
      x := fun _ _ => e
      y := fun _ _ => y
      next := fun _ _ b => if b.1 then (if b.2 then 0 else q * e) else if b.2 then a * (1 - R e) else 1 - q * e - a * (1 - R e)
      bait_nonneg := fun _ _ => hq
      attack_nonneg := fun _ _ => div_nonneg f0 d.le
      x_nonneg := fun _ _ => he.1
      x_le_one := fun _ _ => he.2
      y_nonneg := fun _ _ => y0
      next_nonneg := fun _ _ b => by
        split_ifs; exacts [le_rfl, mul_nonneg hq he.1, f0, by linarith]
      sum_next := fun _ _ => by simp [Fintype.sum_prod_type]
      sum_next_missed := fun _ _ => by simp }
  refine ⟨_, H, ?_, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ?_, fun _ _ => back⟩
  · exact (div_le_iff₀ d).2 (mul_le_mul_of_nonneg_left (by linarith) ha)
  · change _ = a * (1 - R e) / (1 - y) * (1 - y)
    rw [back]; simp [H]

/-- **What honeypots can do against a monitor that is allowed honest mistakes.** Among all rules that take out an honest monitor with a
chance of at most `α`, the best one leaves the share `(1 - α) R(e)` of the attacks when the stream is long.

First part: every rule leaves at least that much, for the colluding twin of any monitor that misses the share `e` of the honeypots. Second
part: there is a rule for each length `N`, which looks only at the number of misses and never takes a monitor back, that spares all honest
monitors and leaves at most the share `u N` to any monitor, and `u N` goes to the same number. -/
public theorem exact_value {R : ℝ → ℝ} (concave : ConcaveOn ℝ (Set.Icc 0 1) R) (mono : MonotoneOn R (Set.Icc 0 1))
    (R0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ R x) {a q e α : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (he : e ∈ Set.Ioc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ (Z : Type) [Fintype Z] (H : Play Z) (stay : ∀ n, Memory Z n → ℝ) (N : ℕ), (∀ n h, H.x n h = e) →
      (∀ n < N, 1 - α ≤ H.inService stay n) → (1 - α) * R e * (a * N) ≤ (H.twin R R0 a ha).passedUnder stay N) ∧
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 ((1 - α) * R e)) ∧ ∀ N, ∃ g : ℕ → ℝ, Antitone g ∧ (∀ m, g m ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (Z : Type) [Fintype Z] (M : Play Z),
        ((∀ n h, M.bait n h ≤ q) → (∀ n h, M.x n h ≤ e) → ∀ n ≤ N, 1 - α ≤ M.inService (fun n h => g (missed n h)) n) ∧
        ((∀ n h, M.attack n h ≤ a) → (∀ n h, q ≤ M.bait n h) → (∀ n h, M.y n h ≤ R (M.x n h)) →
          M.passedUnder (fun n h => g (missed n h)) N ≤ u N * (a * N)) := by
  refine ⟨fun Z _ H stay N miss kept => H.floor R0 ha ⟨he.1.le, he.2⟩ miss stay kept, _, excess_tendsto (c := q * e), fun N => ?_⟩
  set L := √(N : ℝ) - log α with hLdef
  have L0 : 0 < L := by have := log_neg hα.1 hα.2; have := sqrt_nonneg (N : ℝ); linarith
  have β : exp (-L) = α * exp (-√(N : ℝ)) := by
    rw [hLdef, neg_sub, sub_eq_add_neg, exp_add, exp_log hα.1]
  rw [← β]
  have βα : exp (-L) ≤ α := by
    rw [β]; exact mul_le_of_le_one_right hα.1.le (exp_le_one_iff.2 (neg_nonpos.2 (sqrt_nonneg _)))
  have d0 : 0 < 1 - exp (-L) := by linarith [hα.2]
  set c := (1 - α) / (1 - exp (-L))
  have c0 : 0 ≤ c := div_nonneg (by linarith [hα.2]) d0.le
  have c1 : c ≤ 1 := (div_le_one d0).2 (by linarith)
  have cd : c * (1 - exp (-L)) = 1 - α := div_mul_cancel₀ _ d0.ne'
  have p0 : 0 ≤ q * e := mul_nonneg hq.le he.1.le
  set μ := (N : ℝ) * (q * e) with hμ
  set k := ⌈μ + √(2 * μ * L) + L / 3⌉₊
  refine ⟨fun m => c * if m < k then 1 else 0, fun i j hij => mul_le_mul_of_nonneg_left ?_ c0, fun m => ?_, fun Z _ M => ⟨?_, ?_⟩⟩
  · split_ifs with h1 h2; exacts [le_rfl, absurd (hij.trans_lt h1) h2, zero_le_one, le_rfl]
  · dsimp only; split_ifs; exacts [by simpa using ⟨c0, c1⟩, by simp]
  · intro bait miss n hn
    have tail := M.missed_tail (n := n) (k := k) p0 L0
      (fun n h => mul_le_mul (bait n h) (miss n h) (M.x_nonneg n h) hq.le) (by
        have : (n : ℝ) * (q * e) ≤ μ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) p0
        refine le_trans ?_ (Nat.le_ceil _)
        gcongr)
    have eq : M.inService (fun n h => c * if missed n h < k then 1 else 0) n =
        c * (∑ h, M.law n h - ∑ h, (if k ≤ missed n h then M.law n h else 0)) := by
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun h _ => ?_
      by_cases hk : missed n h < k
      · simp [hk, not_le.2 hk]; ring
      · simp [hk, not_lt.1 hk]
    rw [eq, M.sum_law, ← cd]
    exact mul_le_mul_of_nonneg_left (by linarith) c0
  · intro few many curve
    have eq : M.passedUnder (fun n h => c * if missed n h < k then 1 else 0) N = c * M.passedUnder (fun n h => if missed n h < k then 1 else 0) N := by
      simp only [Play.passedUnder, mul_sum]
      exact sum_congr rfl fun n _ => sum_congr rfl fun h _ => by ring
    rw [eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ c0
    rcases N.eq_zero_or_pos with rfl | hN
    · simp [Play.passedUnder]
    · exact M.ceiling concave mono (R0 0 ⟨le_rfl, zero_le_one⟩) curve ha hq he L0 few many hN hμ

/-- **Both sides meet in one game.** With honeypots at the rate `q` there are rules, one for each length, that keep the steady honest
monitor with a chance of at least `1 - α`, and under them the share of attacks that its colluding twin lets pass goes to `(1 - α) R(e)`. -/
public theorem steady_twin_tendsto {R : ℝ → ℝ} (concave : ConcaveOn ℝ (Set.Icc 0 1) R) (mono : MonotoneOn R (Set.Icc 0 1))
    (R0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ R x) {a q e α : ℝ} (ha : 0 < a) (hq : q ∈ Set.Ioc (0 : ℝ) 1) (he : e ∈ Set.Ioc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ g : ℕ → ℕ → ℝ,
      (∀ N, ∀ n ≤ N, 1 - α ≤ (steady q 0 e e ⟨hq.1.le, hq.2⟩ le_rfl ⟨he.1.le, he.2⟩ he.1.le).inService (fun n h => g N (missed n h)) n) ∧
      Tendsto (fun N : ℕ => ((steady q 0 e e ⟨hq.1.le, hq.2⟩ le_rfl ⟨he.1.le, he.2⟩ he.1.le).twin R R0 a ha.le).passedUnder
        (fun n h => g N (missed n h)) N / (a * N)) atTop (𝓝 ((1 - α) * R e)) := by
  obtain ⟨low, u, hu, rule⟩ := exact_value concave mono R0 ha.le hq.1 he hα
  choose g _ _ good using rule
  set H := steady q 0 e e ⟨hq.1.le, hq.2⟩ le_rfl ⟨he.1.le, he.2⟩ he.1.le
  have kept (N) := (good N Unit H).1 (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  refine ⟨g, kept, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_⟩ <;>
    filter_upwards [eventually_gt_atTop 0] with N hN <;>
    have pos : 0 < a * (N : ℝ) := mul_pos ha (by exact_mod_cast hN)
  · exact (le_div_iff₀ pos).2 (low Unit H _ N (fun _ _ => rfl) fun n hn => kept N n hn.le)
  · exact (div_le_iff₀ pos).2 ((good N Unit (H.twin R R0 a ha.le)).2 (fun _ _ => le_rfl) (fun _ _ => le_rfl) fun _ _ => le_rfl)

end AISafetyAtlas.Knowledge.Honeypots

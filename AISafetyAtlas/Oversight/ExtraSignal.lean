module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Can one more safety signal lead to more violations?

An AI provider complies with a rule or violates it. A reviewer sees `n` independent signals about this and then decides whether to correct. Each signal is positive with the chance `a`
if the provider complies, and with the greater chance `b` if it violates. A correction has a cost, so the reviewer corrects only if a violation is likely enough. The provider knows all
this, and the reviewer cannot promise to act otherwise.

* `never_certain` -- in every equilibrium violations have a chance strictly between 0 and 1. No number of signals ends them.
* `one_more` -- **one more signal changes the odds of a violation by one of exactly two factors.** The reviewer mixes at one count of positive signals. Either this count stays, and the
  odds go UP by the factor `(1 - a) / (1 - b)`; or it moves up by one, and they go down by the factor `a / b`.
* `more_violations` -- so if the count stays, violations become more frequent.
* `third_signal_hurts` -- **and the reviewer can be worse off.** With signals that are positive in 90 percent of violations and in 20 percent of other cases, the third one raises the
  violations from 16.5 to 61 percent, and the loss of the reviewer becomes more than three times as large.

So violations fall exactly if that count goes up by one. If it stays, the reviewer corrects less often at that count, which invites violations. A reviewer who is bound in advance to a rule can always leave a signal out, and is not harmed by it.

## Scope

* One provider and one reviewer, who know all chances and payoffs. The signals are independent, given what the provider did, and equally good.
* `one_more` compares equilibria in which the reviewer mixes at some count, for `n` and for `n + 1` signals. That there is such an equilibrium is proved only in the example.
* The effect is large only if a correction is dear: in the example it costs 80 percent of the damage that it avoids.
* Signals cost nothing here. That a violation loses more when corrected than a wrong correction costs is assumed.

## Provenance

Inspection games are an old subject, and that better monitoring can lead to more violations is known there in other forms. The closest work found is a model
by Y. Deutsch, N. Goldberg and Y. Perlman (European Journal of Operational Research 274, 2019) in which monitoring technology can make more firms pollute, shown there by examples. No novelty is claimed.
-/

namespace AISafetyAtlas.Oversight.ExtraSignal

open Finset

/-- The numbers of the game. -/
public structure Game where
  /-- The chance of a positive signal if the provider complies. -/
  a : ℝ
  /-- The chance of a positive signal if the provider violates the rule. -/
  b : ℝ
  /-- What the provider gains by a violation that is not corrected. -/
  G : ℝ
  /-- What the provider loses by a violation that is corrected. -/
  L : ℝ
  /-- What the provider loses by a wrong correction. -/
  M : ℝ
  /-- What a correction costs the reviewer. -/
  c : ℝ
  /-- The damage of a violation that is not corrected. -/
  D : ℝ
  a0 : 0 < a
  ab : a < b
  b1 : b < 1
  G0 : 0 < G
  M0 : 0 ≤ M
  ML : M < L
  c0 : 0 < c
  cD : c < D

/-- The chance of `j` positive signals among `n`. -/
@[expose] public def pos (q : ℝ) (n j : ℕ) : ℝ := n.choose j * q ^ j * (1 - q) ^ (n - j)

/-- The chance of a correction, if `r j` is the chance of a correction after `j` positive signals. -/
@[expose] public def corrected (q : ℝ) (n : ℕ) (r : ℕ → ℝ) : ℝ := ∑ j ∈ range (n + 1), pos q n j * r j

/-- What the reviewer gains by a correction after `j` positive signals, if violations have the chance `v`. -/
@[expose] public def gain (g : Game) (n : ℕ) (v : ℝ) (j : ℕ) : ℝ := v * (g.D - g.c) * pos g.b n j - (1 - v) * g.c * pos g.a n j

/-- An equilibrium with `n` signals: `v` is the chance of a violation, and `r` is the rule of the reviewer. Nobody gains by acting otherwise. -/
public structure Equilibrium (g : Game) (n : ℕ) (v : ℝ) (r : ℕ → ℝ) : Prop where
  chance : 0 ≤ v ∧ v ≤ 1
  rule : ∀ j, 0 ≤ r j ∧ r j ≤ 1
  acts : ∀ j ≤ n, 0 < gain g n v j → r j = 1
  waits : ∀ j ≤ n, gain g n v j < 0 → r j = 0
  violates : 0 < v → -g.M * corrected g.a n r ≤ g.G - (g.G + g.L) * corrected g.b n r
  complies : v < 1 → g.G - (g.G + g.L) * corrected g.b n r ≤ -g.M * corrected g.a n r

/-- The mean loss of the reviewer: the damage of violations that are not corrected, and the cost of all corrections. -/
@[expose] public def loss (g : Game) (n : ℕ) (v : ℝ) (r : ℕ → ℝ) : ℝ :=
  v * g.D * (1 - corrected g.b n r) + g.c * (v * corrected g.b n r + (1 - v) * corrected g.a n r)

/-- Each count has a positive chance. -/
private theorem pos_pos_of {q : ℝ} (q0 : 0 < q) (q1 : q < 1) {n j : ℕ} (h : j ≤ n) : 0 < pos q n j :=
  mul_pos (mul_pos (Nat.cast_pos.2 (Nat.choose_pos h)) (pow_pos q0 _)) (pow_pos (sub_pos.2 q1) _)

/-- The chances of all counts add up to one. -/
private theorem sum_pos_eq (q : ℝ) (n : ℕ) : ∑ j ∈ range (n + 1), pos q n j = 1 := by
  have h := add_pow q (1 - q) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  exact sum_congr rfl fun j _ => by rw [pos]; ring

/-- One more signal is positive or not. -/
private theorem pos_succ (q : ℝ) {n j : ℕ} (h : j ≤ n) : pos q (n + 1) (j + 1) = q * pos q n j + (1 - q) * pos q n (j + 1) := by
  rw [pos, pos, pos, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
  rcases h.eq_or_lt with rfl | h
  · rw [Nat.choose_succ_self]; push_cast; ring
  · obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by omega⟩
    rw [hm, show n - (j + 1) = m by omega]; ring

/-- More than `k` positive signals among `n + 1`. -/
private theorem tail_succ (q : ℝ) {n k : ℕ} (h : k ≤ n) :
    ∑ j ∈ Ico (k + 1) (n + 1 + 1), pos q (n + 1) j = ∑ j ∈ Ico (k + 1) (n + 1), pos q n j + q * pos q n k := by
  have last : pos q n (n + 1) = 0 := by simp [pos]
  have top := sum_Ico_succ_top (show k + 1 ≤ n + 1 by omega) fun j => pos q n j
  have bot := sum_eq_sum_Ico_succ_bot (show k < n + 1 by omega) fun j => pos q n j
  rw [← sum_Ico_add' (fun j => pos q (n + 1) j) k (n + 1) 1,
    sum_congr rfl fun j hj => pos_succ q (Nat.lt_succ_iff.1 (mem_Ico.1 hj).2), sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_Ico_add' (fun j => pos q n j) k (n + 1) 1, top, last, bot]
  ring

/-- The same for what a correction takes from the provider who violates, less what it takes from one who complies. -/
private theorem weigh_succ (P M a b : ℝ) {n k : ℕ} (h : k ≤ n) :
    ∑ j ∈ Ico (k + 1) (n + 1 + 1), (P * pos b (n + 1) j - M * pos a (n + 1) j) =
      ∑ j ∈ Ico (k + 1) (n + 1), (P * pos b n j - M * pos a n j) + (P * (b * pos b n k) - M * (a * pos a n k)) := by
  simp only [sum_sub_distrib, ← mul_sum, tail_succ _ h]; ring

/-- The common factor of a count does not matter for the sign. -/
private theorem sign_iff (P M a b : ℝ) {n j : ℕ} (h : j ≤ n) :
    M * pos a n j < P * pos b n j ↔ M * (a ^ j * (1 - a) ^ (n - j)) < P * (b ^ j * (1 - b) ^ (n - j)) := by
  have C0 : (0 : ℝ) < n.choose j := Nat.cast_pos.2 (Nat.choose_pos h)
  rw [show M * pos a n j = n.choose j * (M * (a ^ j * (1 - a) ^ (n - j))) by rw [pos]; ring,
    show P * pos b n j = n.choose j * (P * (b ^ j * (1 - b) ^ (n - j))) by rw [pos]; ring]
  exact mul_lt_mul_iff_right₀ C0

/-- A further positive signal among `n + 1` keeps the sign. -/
private theorem sign_up {P M a b : ℝ} (M0 : 0 ≤ M) (a0 : 0 < a) (ab : a < b) (b1 : b < 1) {n k : ℕ}
    (s : M * (a ^ k * (1 - a) ^ (n - k)) < P * (b ^ k * (1 - b) ^ (n - k))) :
    M * (a ^ (k + 1) * (1 - a) ^ (n + 1 - (k + 1))) < P * (b ^ (k + 1) * (1 - b) ^ (n + 1 - (k + 1))) := by
  have w0 : 0 ≤ M * (a ^ k * (1 - a) ^ (n - k)) := mul_nonneg M0 (mul_nonneg (pow_nonneg a0.le _) (pow_nonneg (by linarith) _))
  rw [Nat.add_sub_add_right]
  calc _ = M * (a ^ k * (1 - a) ^ (n - k)) * a := by ring
    _ ≤ M * (a ^ k * (1 - a) ^ (n - k)) * b := mul_le_mul_of_nonneg_left ab.le w0
    _ < P * (b ^ k * (1 - b) ^ (n - k)) * b := mul_lt_mul_of_pos_right s (a0.trans ab)
    _ = _ := by ring

/-- More positive signals keep the sign. -/
private theorem sign_mono {P M a b : ℝ} (M0 : 0 ≤ M) (a0 : 0 < a) (ab : a < b) (b1 : b < 1) {n j j' : ℕ} (h : j ≤ j') (hn : j' ≤ n)
    (s : M * (a ^ j * (1 - a) ^ (n - j)) < P * (b ^ j * (1 - b) ^ (n - j))) :
    M * (a ^ j' * (1 - a) ^ (n - j')) < P * (b ^ j' * (1 - b) ^ (n - j')) := by
  induction j', h using Nat.le_induction with
  | base => exact s
  | succ i hi ih =>
    have ih := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, n - i = m + 1 := ⟨n - i - 1, by omega⟩
    rw [hm] at ih
    rw [show n - (i + 1) = m by omega]
    have w0 : 0 ≤ M * (a ^ i * (1 - a) ^ m) := mul_nonneg M0 (mul_nonneg (pow_nonneg a0.le _) (pow_nonneg (by linarith) _))
    have key : M * (a ^ i * (1 - a) ^ m) < P * (b ^ i * (1 - b) ^ m) := by
      refine lt_of_mul_lt_mul_right ?_ (sub_nonneg.2 b1.le)
      calc _ ≤ M * (a ^ i * (1 - a) ^ m) * (1 - a) := mul_le_mul_of_nonneg_left (by linarith) w0
        _ = M * (a ^ i * (1 - a) ^ (m + 1)) := by ring
        _ < _ := ih
        _ = _ := by ring
    calc _ = M * (a ^ i * (1 - a) ^ m) * a := by ring
      _ ≤ M * (a ^ i * (1 - a) ^ m) * b := mul_le_mul_of_nonneg_left ab.le w0
      _ < P * (b ^ i * (1 - b) ^ m) * b := mul_lt_mul_of_pos_right key (a0.trans ab)
      _ = _ := by ring

/-- More positive signals speak more for a violation. -/
private theorem ratio_lt {a b : ℝ} (a0 : 0 < a) (ab : a < b) (b1 : b < 1) {n j j' : ℕ} (h : j < j') (hn : j' ≤ n) :
    pos a n j' * pos b n j < pos a n j * pos b n j' := by
  obtain ⟨d, rfl⟩ : ∃ d, j' = j + d := ⟨j' - j, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, n - (j + d) = m := ⟨_, rfl⟩
  have b0 := a0.trans ab
  have d0 : d ≠ 0 := by omega
  have key : (a * (1 - b)) ^ d < (b * (1 - a)) ^ d := pow_lt_pow_left₀ (by nlinarith) (mul_nonneg a0.le (by linarith)) d0
  have q0 : 0 < (n.choose (j + d) : ℝ) * n.choose j * (a ^ j * b ^ j * (1 - a) ^ m * (1 - b) ^ m) := by
    have h1 : (0 : ℝ) < n.choose (j + d) := Nat.cast_pos.2 (Nat.choose_pos hn)
    have h2 : (0 : ℝ) < n.choose j := Nat.cast_pos.2 (Nat.choose_pos (by omega))
    have h3 : 0 < 1 - a := by linarith
    have h4 : 0 < 1 - b := by linarith
    positivity
  have := mul_lt_mul_of_pos_left key q0
  rw [pos, pos, pos, pos, hm, show n - j = m + d by omega]
  calc _ = _ := by rw [mul_pow, pow_add, pow_add]; ring
    _ < _ := this
    _ = _ := by rw [mul_pow, pow_add, pow_add]; ring

/-- In every equilibrium violations happen, but not always. -/
public theorem never_certain {g : Game} {n : ℕ} {v : ℝ} {r : ℕ → ℝ} (E : Equilibrium g n v r) : 0 < v ∧ v < 1 := by
  have a1 := g.ab.trans g.b1
  have b0 := g.a0.trans g.ab
  have G0 := g.G0
  have ML := g.ML
  constructor
  · refine lt_of_le_of_ne E.chance.1 fun h => ?_
    subst h
    have z : ∀ q, corrected q n r = 0 := fun q => sum_eq_zero fun j hj => by
      have hj := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rw [E.waits j hj, mul_zero]
      have := mul_pos g.c0 (pos_pos_of g.a0 a1 hj)
      rw [gain]; linarith
    have := E.complies one_pos
    rw [z, z] at this
    linarith
  · refine lt_of_le_of_ne E.chance.2 fun h => ?_
    subst h
    have z : ∀ q, corrected q n r = 1 := fun q => by
      rw [← sum_pos_eq q n]
      refine sum_congr rfl fun j hj => ?_
      have hj := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rw [E.acts j hj, mul_one]
      have := mul_pos (sub_pos.2 g.cD) (pos_pos_of b0 g.b1 hj)
      rw [gain]; linarith
    have := E.violates one_pos
    rw [z, z] at this
    linarith

/-- Where the reviewer mixes, a correction gains nothing and loses nothing. -/
private theorem gain_eq {g : Game} {n k : ℕ} {v : ℝ} {r : ℕ → ℝ} (E : Equilibrium g n v r) (hk : k ≤ n) (mixes : 0 < r k ∧ r k < 1) : gain g n v k = 0 := by
  rcases lt_trichotomy (gain g n v k) 0 with h | h | h
  · exact absurd (E.waits k hk h) mixes.1.ne'
  · exact h
  · exact absurd (E.acts k hk h) mixes.2.ne

/-- The odds of a violation, if the reviewer mixes after `k` positive signals. -/
private theorem odds_eq {g : Game} {n k : ℕ} {v : ℝ} {r : ℕ → ℝ} (E : Equilibrium g n v r) (hk : k ≤ n) (mixes : 0 < r k ∧ r k < 1) :
    v / (1 - v) = g.c / (g.D - g.c) * (g.a / g.b) ^ k * ((1 - g.a) / (1 - g.b)) ^ (n - k) := by
  have h := gain_eq E hk mixes
  have v1 : 1 - v ≠ 0 := (sub_pos.2 (never_certain E).2).ne'
  have b0 := g.a0.trans g.ab
  have h1 := sub_pos.2 g.cD
  have h2 := sub_pos.2 g.b1
  have C0 : (n.choose k : ℝ) ≠ 0 := (Nat.cast_pos.2 (Nat.choose_pos hk)).ne'
  rw [div_pow, div_pow, div_mul_div_comm, div_mul_div_comm, div_eq_div_iff v1 (by positivity)]
  refine mul_left_cancel₀ C0 ?_
  rw [gain, pos, pos] at h
  linear_combination h

/-- What an equilibrium says about the count `k` at which the reviewer mixes: acting there hurts the provider who violates more, acting only
above `k` is too little to keep the provider from violating, and acting from `k` on is more than enough. -/
private theorem cut {g : Game} {n k : ℕ} {v : ℝ} {r : ℕ → ℝ} (E : Equilibrium g n v r) (hk : k ≤ n) (mixes : 0 < r k ∧ r k < 1) :
    g.M * (g.a ^ k * (1 - g.a) ^ (n - k)) < (g.G + g.L) * (g.b ^ k * (1 - g.b) ^ (n - k)) ∧
    ∑ j ∈ Ico (k + 1) (n + 1), ((g.G + g.L) * pos g.b n j - g.M * pos g.a n j) < g.G ∧
    g.G < ∑ j ∈ Ico k (n + 1), ((g.G + g.L) * pos g.b n j - g.M * pos g.a n j) := by
  obtain ⟨v0, v1⟩ := never_certain E
  have a1 := g.ab.trans g.b1
  have b0 := g.a0.trans g.ab
  have h := gain_eq E hk mixes
  have X0 : 0 < v * (g.D - g.c) := mul_pos v0 (sub_pos.2 g.cD)
  have Y0 : 0 < (1 - v) * g.c := mul_pos (sub_pos.2 v1) g.c0
  have pk := pos_pos_of b0 g.b1 hk
  have h' : v * (g.D - g.c) * pos g.b n k = (1 - v) * g.c * pos g.a n k := by rw [gain] at h; linarith
  have low : ∀ j < k, r j = 0 := fun j hj => E.waits j (by omega) <| by
    have := mul_lt_mul_of_pos_left (ratio_lt g.a0 g.ab g.b1 hj hk) Y0
    rw [gain, sub_neg]
    refine lt_of_mul_lt_mul_right ?_ pk.le
    calc _ = v * (g.D - g.c) * pos g.b n k * pos g.b n j := by ring
      _ = (1 - v) * g.c * (pos g.a n k * pos g.b n j) := by rw [h']; ring
      _ < _ := this
      _ = _ := by ring
  have high : ∀ j, k < j → j ≤ n → r j = 1 := fun j hj hn => E.acts j hn <| by
    have := mul_lt_mul_of_pos_left (ratio_lt g.a0 g.ab g.b1 hj hn) Y0
    rw [gain, sub_pos]
    refine lt_of_mul_lt_mul_right ?_ pk.le
    calc _ = (1 - v) * g.c * (pos g.a n j * pos g.b n k) := by ring
      _ < _ := this
      _ = v * (g.D - g.c) * pos g.b n k * pos g.b n j := by rw [h']; ring
      _ = _ := by ring
  have corr : ∀ q, corrected q n r = ∑ j ∈ Ico (k + 1) (n + 1), pos q n j + pos q n k * r k := fun q => by
    rw [corrected, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le k) (by omega : k ≤ n + 1),
      sum_eq_zero fun j hj => by rw [low j (mem_Ico.1 hj).2, mul_zero], sum_eq_sum_Ico_succ_bot (by omega), zero_add, add_comm]
    congr 1
    exact sum_congr rfl fun j hj => by rw [high j (by have := (mem_Ico.1 hj).1; omega) (by have := (mem_Ico.1 hj).2; omega), mul_one]
  have same : (g.G + g.L) * corrected g.b n r - g.M * corrected g.a n r = g.G := by
    have := E.violates v0
    have := E.complies v1
    linarith
  rw [corr, corr] at same
  have T : ∑ j ∈ Ico (k + 1) (n + 1), ((g.G + g.L) * pos g.b n j - g.M * pos g.a n j) =
      (g.G + g.L) * ∑ j ∈ Ico (k + 1) (n + 1), pos g.b n j - g.M * ∑ j ∈ Ico (k + 1) (n + 1), pos g.a n j := by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  have bot := sum_eq_sum_Ico_succ_bot (show k < n + 1 by omega) fun j => (g.G + g.L) * pos g.b n j - g.M * pos g.a n j
  have sign : g.M * pos g.a n k < (g.G + g.L) * pos g.b n k := by
    by_contra hs
    have all : ∑ j ∈ range (n + 1), ((g.G + g.L) * pos g.b n j - g.M * pos g.a n j) = g.G + g.L - g.M := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_pos_eq, sum_pos_eq, mul_one, mul_one]
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le k) (by omega : k ≤ n + 1), bot, T] at all
    have neg : ∑ j ∈ Ico 0 k, ((g.G + g.L) * pos g.b n j - g.M * pos g.a n j) ≤ 0 := sum_nonpos fun j hj => by
      have hj := (mem_Ico.1 hj).2
      by_contra hc
      have hc : g.M * pos g.a n j < (g.G + g.L) * pos g.b n j := by linarith
      exact hs ((sign_iff _ _ _ _ hk).2 (sign_mono g.M0 g.a0 g.ab g.b1 hj.le hk ((sign_iff _ _ _ _ (by omega)).1 hc)))
    have ML := g.ML
    have : ((g.G + g.L) * pos g.b n k - g.M * pos g.a n k) * (1 - r k) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [mixes.2])
    linarith
  have d0 : 0 < (g.G + g.L) * pos g.b n k - g.M * pos g.a n k := by linarith
  have e1 := mul_pos d0 mixes.1
  have e2 := mul_pos d0 (sub_pos.2 mixes.2)
  refine ⟨(sign_iff _ _ _ _ hk).1 sign, ?_, ?_⟩
  · rw [T]; linarith
  · rw [bot, T]; linarith

/-- The count at which the reviewer mixes stays or goes up by one. -/
private theorem cut_moves {g : Game} {n k k' : ℕ} {v v' : ℝ} {r r' : ℕ → ℝ} (E : Equilibrium g n v r) (E' : Equilibrium g (n + 1) v' r') (hk : k ≤ n)
    (hk' : k' ≤ n + 1) (mixes : 0 < r k ∧ r k < 1) (mixes' : 0 < r' k' ∧ r' k' < 1) : k' = k ∨ k' = k + 1 := by
  obtain ⟨s, A, B⟩ := cut E hk mixes
  obtain ⟨s', A', B'⟩ := cut E' hk' mixes'
  by_contra hn
  push Not at hn
  rcases lt_or_ge k' k with h | h
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have up := weigh_succ (g.G + g.L) g.M g.a g.b (show i ≤ n by omega)
    have split := sum_Ico_consecutive (fun j => (g.G + g.L) * pos g.b (n + 1) j - g.M * pos g.a (n + 1) j) (show k' + 1 ≤ i + 1 by omega)
      (show i + 1 ≤ n + 1 + 1 by omega)
    have more : 0 ≤ ∑ j ∈ Ico (k' + 1) (i + 1), ((g.G + g.L) * pos g.b (n + 1) j - g.M * pos g.a (n + 1) j) := sum_nonneg fun j hj => by
      have hj := mem_Ico.1 hj
      have := (sign_iff _ _ _ _ (by omega)).2 (sign_mono g.M0 g.a0 g.ab g.b1 (show k' ≤ j by omega) (show j ≤ n + 1 by omega) s')
      linarith
    have t := sign_mono g.M0 g.a0 g.ab g.b1 (show k' ≤ i + 1 by omega) (show i + 1 ≤ n + 1 by omega) s'
    rw [Nat.add_sub_add_right] at t
    have t' : g.M * (g.a * pos g.a n i) < (g.G + g.L) * (g.b * pos g.b n i) := by
      have C0 : (0 : ℝ) < n.choose i := Nat.cast_pos.2 (Nat.choose_pos (by omega))
      have := mul_lt_mul_of_pos_left t C0
      rw [pos, pos]
      calc _ = _ := by ring
        _ < _ := this
        _ = _ := by ring
    linarith
  · have h2 : k + 2 ≤ k' := by omega
    have up := weigh_succ (g.G + g.L) g.M g.a g.b (show k + 1 ≤ n by omega)
    have bot := sum_eq_sum_Ico_succ_bot (show k + 1 < n + 1 by omega) fun j => (g.G + g.L) * pos g.b n j - g.M * pos g.a n j
    have split := sum_Ico_consecutive (fun j => (g.G + g.L) * pos g.b (n + 1) j - g.M * pos g.a (n + 1) j) (show k + 1 + 1 ≤ k' by omega)
      (show k' ≤ n + 1 + 1 by omega)
    have t := sign_up g.M0 g.a0 g.ab g.b1 s
    have more : 0 ≤ ∑ j ∈ Ico (k + 1 + 1) k', ((g.G + g.L) * pos g.b (n + 1) j - g.M * pos g.a (n + 1) j) := sum_nonneg fun j hj => by
      have hj := mem_Ico.1 hj
      have := (sign_iff _ _ _ _ (by omega)).2 (sign_mono g.M0 g.a0 g.ab g.b1 (show k + 1 ≤ j by omega) (show j ≤ n + 1 by omega) t)
      linarith
    have t' : g.M * ((1 - g.a) * pos g.a n (k + 1)) < (g.G + g.L) * ((1 - g.b) * pos g.b n (k + 1)) := by
      have C0 : (0 : ℝ) < n.choose (k + 1) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
      have := mul_lt_mul_of_pos_left t C0
      rw [show n + 1 - (k + 1) = n - (k + 1) + 1 by omega] at this
      rw [pos, pos]
      calc _ = _ := by ring
        _ < _ := this
        _ = _ := by ring
    linarith

/-- **One more signal.** The count at which the reviewer mixes stays or goes up by one. In the first case the odds of a violation go up by the factor
`(1 - a) / (1 - b)`, in the second they go down by the factor `a / b`. -/
public theorem one_more {g : Game} {n k k' : ℕ} {v v' : ℝ} {r r' : ℕ → ℝ} (E : Equilibrium g n v r) (E' : Equilibrium g (n + 1) v' r') (hk : k ≤ n)
    (hk' : k' ≤ n + 1) (mixes : 0 < r k ∧ r k < 1) (mixes' : 0 < r' k' ∧ r' k' < 1) :
    (k' = k ∧ v' / (1 - v') = v / (1 - v) * ((1 - g.a) / (1 - g.b))) ∨ (k' = k + 1 ∧ v' / (1 - v') = v / (1 - v) * (g.a / g.b)) := by
  rw [odds_eq E hk mixes, odds_eq E' hk' mixes']
  rcases cut_moves E E' hk hk' mixes mixes' with rfl | rfl
  · refine Or.inl ⟨rfl, ?_⟩
    rw [show n + 1 - k' = n - k' + 1 by omega, pow_succ]; ring
  · refine Or.inr ⟨rfl, ?_⟩
    rw [Nat.add_sub_add_right, pow_succ]; ring

/-- **If the reviewer still acts at the same count, one more signal means more violations.** If the count goes up, it means fewer. -/
public theorem more_violations {g : Game} {n k k' : ℕ} {v v' : ℝ} {r r' : ℕ → ℝ} (E : Equilibrium g n v r) (E' : Equilibrium g (n + 1) v' r') (hk : k ≤ n)
    (hk' : k' ≤ n + 1) (mixes : 0 < r k ∧ r k < 1) (mixes' : 0 < r' k' ∧ r' k' < 1) : (v < v' ↔ k' = k) ∧ (v' < v ↔ k' = k + 1) := by
  obtain ⟨v0, v1⟩ := never_certain E
  obtain ⟨v0', v1'⟩ := never_certain E'
  have w := sub_pos.2 v1
  have w' := sub_pos.2 v1'
  have o : 0 < v / (1 - v) := div_pos v0 w
  have b0 := g.a0.trans g.ab
  have ab := g.ab
  rcases one_more E E' hk hk' mixes mixes' with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · have f : 1 < (1 - g.a) / (1 - g.b) := by rw [one_lt_div (sub_pos.2 g.b1)]; linarith
    have : v / (1 - v) < v' / (1 - v') := by rw [e]; exact lt_mul_of_one_lt_right o f
    rw [div_lt_div_iff₀ w w'] at this
    have lt : v < v' := by linarith
    exact ⟨iff_of_true lt rfl, iff_of_false lt.not_gt (by omega)⟩
  · have f : g.a / g.b < 1 := by rwa [div_lt_one b0]
    have : v' / (1 - v') < v / (1 - v) := by rw [e]; exact mul_lt_of_lt_one_right o f
    rw [div_lt_div_iff₀ w' w] at this
    have lt : v' < v := by linarith
    exact ⟨iff_of_false lt.not_gt (by omega), iff_of_true lt rfl⟩

/-- **The third signal hurts.** A game in which violations go from 16/97 with two signals to 128/209 with three, and the loss of the reviewer more than
triples. In both equilibria the reviewer mixes after two positive signals. -/
public theorem third_signal_hurts : ∃ (g : Game) (r r' : ℕ → ℝ), g.a = 1 / 5 ∧ g.b = 9 / 10 ∧ Equilibrium g 2 (16 / 97) r ∧ Equilibrium g 3 (128 / 209) r' ∧
    (0 < r 2 ∧ r 2 < 1) ∧ (0 < r' 2 ∧ r' 2 < 1) ∧ 3 * loss g 2 (16 / 97) r < loss g 3 (128 / 209) r' := by
  let g : Game := ⟨1 / 5, 9 / 10, 7, 2, 1, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let r : ℕ → ℝ := fun j => if j = 2 then 28 / 29 else 0
  let r' : ℕ → ℝ := fun j => if j = 2 then 149 / 697 else if j = 3 then 1 else 0
  have c1 : corrected g.b 2 r = 81 / 100 * (28 / 29) := by norm_num [corrected, sum_range_succ, pos, g, r, Nat.choose]
  have c2 : corrected g.a 2 r = 1 / 25 * (28 / 29) := by norm_num [corrected, sum_range_succ, pos, g, r, Nat.choose]
  have c3 : corrected g.b 3 r' = 243 / 1000 * (149 / 697) + 729 / 1000 := by norm_num [corrected, sum_range_succ, pos, g, r', Nat.choose]
  have c4 : corrected g.a 3 r' = 12 / 125 * (149 / 697) + 1 / 125 := by norm_num [corrected, sum_range_succ, pos, g, r', Nat.choose]
  refine ⟨g, r, r', rfl, rfl, ⟨by norm_num, fun j => ?_, fun j hj => ?_, fun j hj => ?_, fun _ => ?_, fun _ => ?_⟩,
    ⟨by norm_num, fun j => ?_, fun j hj => ?_, fun j hj => ?_, fun _ => ?_, fun _ => ?_⟩, by norm_num [r], by norm_num [r'], ?_⟩
  · simp only [r]; split_ifs <;> norm_num
  · interval_cases j <;> norm_num [gain, pos, g, r, Nat.choose]
  · interval_cases j <;> norm_num [gain, pos, g, r, Nat.choose]
  · rw [c1, c2]; norm_num [g]
  · rw [c1, c2]; norm_num [g]
  · simp only [r']; split_ifs <;> norm_num
  · interval_cases j <;> norm_num [gain, pos, g, r', Nat.choose]
  · interval_cases j <;> norm_num [gain, pos, g, r', Nat.choose]
  · rw [c3, c4]; norm_num [g]
  · rw [c3, c4]; norm_num [g]
  · rw [loss, loss, c1, c2, c3, c4]; norm_num [g]

end AISafetyAtlas.Oversight.ExtraSignal

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Can an AI judge save human checks when failures are rare?

An AI judge reads all outputs and sorts them into groups, for example "flagged" and "cleared", or by a score. People then check `n` outputs, and may choose the group of the next
check after each result. From the results they compute an upper limit for the share of bad outputs. This limit has to be right with the chance `1 - α` whatever the judge is worth.

* `judge_saves_nothing` -- **if all checks come out clean, the limit is not lower than it would be without a judge.** This holds for each judge, each number of groups, and each way to
  choose the checks. `still_possible` is the reason, for any results.
* `people_alone` -- the limit `1 - α ^ (1/n)` for `n` clean checks is right for people who check random outputs without a judge. So it is the exact answer.
* `checks_needed`, `one_in_a_thousand` -- to show that less than one output in 1000 is bad, with 95 percent, takes at least 2995 clean checks, with a judge or without.
* `stopping_early_saves_nothing` -- the same if the plan may stop at any time, and stops after `k` clean checks.
* `right_flags`, `flags_reached` -- **a judge with right flags does save checks, up to a floor.** If each checked flag is bad and each checked cleared output is clean, the limit cannot
  be below the flagged share `f` plus `(1 - f) (1 - α ^ (1/k))`, with `k` checks among cleared outputs. A simple plan reaches this: count every flagged output as bad, and check only
  cleared ones. It is right also if the judge is worthless, so nobody has to trust the judge.

So nobody gets below 2995 clean checks for "one in 1000". A judge helps in another way: without one, people meet some of the bad outputs, and then the checks are not clean. A judge that
flags them takes them out of the way. This works only as long as the flagged share, with its false alarms, is below the target.

## Scope

* This is about an upper limit after clean checks. A judge can still help to find bad outputs, and to estimate a share that is not small.
* The limit has to be right in each possible world, also where the judge is worthless. With earlier proof that the judge misses little one can do better, and the result then rests on
  this proof.
* There is a largest number of checks, and a plan may stop before it (`stopping_early_saves_nothing`). The outputs of a group are drawn at random and independently, and people make no mistakes.
* The shares of the groups are known exactly, as the judge reads everything.

## Provenance

The limit without a judge is the textbook one for `n` clean checks. The proof looks at the world in which all groups are equally bad. A short search found
no statement of this for a judge. Methods that find rare failures with far fewer runs, such as E. Kim and others (arXiv:2605.11209), choose which inputs to run, and rest on a model of
where failures are; they save runs of the AI, and are no contradiction. No novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.JudgeFloor

open Finset

variable {G : Type*} [Fintype G] {n : ℕ}

/-- A way to choose the group of the check `i` from the results of the checks before it (`true` is a bad output). -/
@[expose] public def Plan (G : Type*) (n : ℕ) : Type _ := (i : Fin n) → (Fin i → Bool) → G

/-- The group of the check `i`, if the results are `r`. -/
@[expose] public def Plan.at (π : Plan G n) (r : Fin n → Bool) (i : Fin n) : G := π i fun j => r ⟨j, j.isLt.trans i.isLt⟩

/-- The chance of the results `r`, if the group `g` has the share `ρ g` of bad outputs. -/
@[expose] public def chance (π : Plan G n) (ρ : G → ℝ) (r : Fin n → Bool) : ℝ := ∏ i, if r i then ρ (π.at r i) else 1 - ρ (π.at r i)

/-- The upper limit `U` for the share of all outputs that are bad is right with the chance `1 - α`, in each world: `s g` is the share of the group `g` among the
outputs, and nothing is known about the shares `ρ g` of bad outputs. -/
@[expose] public def Valid (π : Plan G n) (s : G → ℝ) (α : ℝ) (U : (Fin n → Bool) → ℝ) : Prop :=
  ∀ ρ : G → ℝ, (∀ g, 0 ≤ ρ g ∧ ρ g ≤ 1) → ∑ r, (if U r < ∑ g, s g * ρ g then chance π ρ r else 0) ≤ α

/-- Results that are likely in some world do not allow a limit below the share of bad outputs in that world. -/
public theorem still_possible {π : Plan G n} {s : G → ℝ} {α : ℝ} {U : (Fin n → Bool) → ℝ} (hU : Valid π s α U) {ρ : G → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g ≤ 1)
    (r : Fin n → Bool) (likely : α < chance π ρ r) : ∑ g, s g * ρ g ≤ U r := by
  by_contra hn
  push Not at hn
  have pos : ∀ r' ∈ (univ : Finset (Fin n → Bool)), 0 ≤ (if U r' < ∑ g, s g * ρ g then chance π ρ r' else 0) := fun r' _ => by
    split_ifs
    · exact prod_nonneg fun i _ => by split_ifs <;> linarith [(hρ (π.at r' i)).1, (hρ (π.at r' i)).2]
    · exact le_rfl
  have h := single_le_sum pos (mem_univ r)
  rw [if_pos hn] at h
  linarith [hU ρ hρ]

/-- **After clean checks a judge has saved nothing.** Each share `x` of bad outputs that gives `n` clean random outputs with a chance above `α` is still possible. -/
public theorem judge_saves_nothing {π : Plan G n} {s : G → ℝ} (whole : ∑ g, s g = 1) {α : ℝ} {U : (Fin n → Bool) → ℝ} (hU : Valid π s α U) {x : ℝ}
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (likely : α < (1 - x) ^ n) : x ≤ U fun _ => false := by
  have h := still_possible hU (ρ := fun _ => x) (fun _ => ⟨x0, x1⟩) (fun _ => false) (by simpa [chance] using likely)
  rwa [← sum_mul, whole, one_mul] at h

/-- **To stop early saves nothing either.** A plan may stop at any time. If it stops after `k` clean checks and then gives the limit `u`, each share `x`
of bad outputs that gives `k` clean random outputs with a chance above `α` is still possible. That the plan stops is said by `stop`: the limit is the
same for all results that begin with `k` clean checks. -/
public theorem stopping_early_saves_nothing {π : Plan G n} {s : G → ℝ} (whole : ∑ g, s g = 1) {α : ℝ} {U : (Fin n → Bool) → ℝ} (hU : Valid π s α U) {k : ℕ} (hk : k ≤ n) {u : ℝ}
    (stop : ∀ r : Fin n → Bool, (∀ i, i.val < k → r i = false) → U r = u) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (likely : α < (1 - x) ^ k) : x ≤ u := by
  by_contra hn
  push Not at hn
  have h := hU (fun _ => x) fun _ => ⟨x0, x1⟩
  rw [← sum_mul, whole, one_mul] at h
  have total : ∑ r : Fin n → Bool, (∏ i, if i.val < k then (if r i then 0 else 1 - x) else if r i then x else 1 - x) = (1 - x) ^ k := by
    have p := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) fun i b => if i.val < k then (if b then 0 else 1 - x) else if b then x else 1 - x
    rw [Fintype.piFinset_univ] at p
    rw [← p]
    calc _ = ∏ i : Fin n, if i.val < k then 1 - x else 1 := prod_congr rfl fun i _ => by split_ifs <;> simp
      _ = ∏ i ∈ range n, if i < k then 1 - x else 1 := (prod_range fun i => if i < k then 1 - x else 1).symm
      _ = _ := by
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        congr 1
        rw [show (range n).filter (· < k) = range k by ext i; simp; omega, card_range]
  have le : (1 - x) ^ k ≤ ∑ r, (if U r < x then chance π (fun _ => x) r else 0) := by
    rw [← total]
    refine sum_le_sum fun r _ => ?_
    by_cases c : ∀ i : Fin n, i.val < k → r i = false
    · rw [if_pos (by rw [stop r c]; exact hn), chance]
      refine (prod_congr rfl fun i _ => ?_).le
      split_ifs with h1 h2 <;> simp_all
    · push Not at c
      obtain ⟨i, h1, h2⟩ := c
      rw [prod_eq_zero (mem_univ i) (by simp [h1, h2])]
      split_ifs
      · exact prod_nonneg fun i _ => by split_ifs <;> linarith
      · exact le_rfl
  linarith

/-- People without a judge: the limit `1 - α ^ (1/n)` after `n` clean checks, and no statement otherwise, is right. -/
public theorem people_alone (hn : 0 < n) {α : ℝ} (a0 : 0 < α) :
    Valid (G := Unit) (n := n) (fun _ _ => ()) (fun _ => 1) α fun r => if r = fun _ => false then 1 - α ^ (1 / (n : ℝ)) else 1 := by
  intro ρ hρ
  have x1 := (hρ ()).2
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have clean : chance (G := Unit) (n := n) (fun _ _ => ()) ρ (fun _ => false) = (1 - ρ ()) ^ n := by
    calc _ = ∏ _i : Fin n, (1 - ρ ()) := prod_congr rfl fun i _ => if_neg Bool.false_ne_true
      _ = _ := by simp
  refine (sum_eq_single_of_mem (fun _ => false) (mem_univ _) fun r _ hr => if_neg ?_).trans_le ?_
  · change ¬ (if r = fun _ => false then 1 - α ^ (1 / (n : ℝ)) else 1) < ∑ g : Unit, 1 * ρ g
    rw [if_neg hr]; simpa using x1
  · split_ifs with h
    · have h' : (if (fun _ : Fin n => false) = fun _ => false then 1 - α ^ (1 / (n : ℝ)) else 1) < ∑ g : Unit, 1 * ρ g := h
      rw [if_pos rfl] at h'
      have h2 : 1 - α ^ (1 / (n : ℝ)) < ρ () := by simpa using h'
      rw [clean]
      calc (1 - ρ ()) ^ n ≤ (α ^ (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ = α := by rw [← Real.rpow_natCast, ← Real.rpow_mul a0.le, one_div_mul_cancel n0, Real.rpow_one]
    · exact a0.le

/-- To show that the share of bad outputs is at most `ε`, there must be so many clean checks that they would be unlikely at `ε`. -/
public theorem checks_needed {π : Plan G n} {s : G → ℝ} (whole : ∑ g, s g = 1) {α : ℝ} {U : (Fin n → Bool) → ℝ} (hU : Valid π s α U) {ε : ℝ}
    (e0 : 0 ≤ ε) (e1 : ε < 1) (shown : U (fun _ => false) ≤ ε) : (1 - ε) ^ n ≤ α := by
  by_contra hn
  push Not at hn
  have near : ∀ᶠ x in nhdsWithin ε (Set.Ioi ε), α < (1 - x) ^ n ∧ x < 1 :=
    nhdsWithin_le_nhds (((show Continuous fun x : ℝ => (1 - x) ^ n by fun_prop).tendsto ε |>.eventually_const_lt hn).and (eventually_lt_nhds e1))
  obtain ⟨x, ⟨h1, h2⟩, h3⟩ := (near.and self_mem_nhdsWithin).exists
  have h3' : ε < x := h3
  linarith [judge_saves_nothing whole hU (e0.trans h3'.le) h2.le h1]

/-- At most one bad output in 1000, with 95%: at least 2995 clean checks, whatever the judge. -/
public theorem one_in_a_thousand {π : Plan G n} {s : G → ℝ} (whole : ∑ g, s g = 1) {U : (Fin n → Bool) → ℝ} (hU : Valid π s (1 / 20) U)
    (shown : U (fun _ => false) ≤ 1 / 1000) : 2995 ≤ n := by
  have h := checks_needed whole hU (by norm_num) (by norm_num) shown
  by_contra hn
  have le : (1 - 1 / 1000 : ℝ) ^ 2994 ≤ (1 - 1 / 1000) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have big : (1 / 20 : ℝ) < (1 - 1 / 1000) ^ 2994 := by
    have a : (97435357 / 125000000 : ℝ) ≤ (1 - 1 / 1000) ^ 249 := by norm_num
    have b : (606985929 / 1000000000 : ℝ) ≤ (1 - 1 / 1000) ^ (249 * 2 + 1) := by
      rw [pow_succ, pow_mul]
      calc _ ≤ (97435357 / 125000000 : ℝ) ^ 2 * (1 - 1 / 1000) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) a 2) (by norm_num)
    rw [show 2994 = (249 * 2 + 1) * 6 from rfl, pow_mul]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) b 6)
  exact absurd (le.trans h) (not_le.2 big)

/-- **When all checked verdicts are right.** The group `true` is the flagged one, with the share `f`. If the checked outputs are bad exactly when they are flagged, and
`k` of them are cleared ones, then each share `x` of bad ones among the cleared outputs that gives `k` clean ones with a chance above `α` is still
possible. -/
public theorem right_flags {π : Plan Bool n} {f α : ℝ} {U : (Fin n → Bool) → ℝ} (hU : Valid π (fun g => if g then f else 1 - f) α U) {r : Fin n → Bool}
    (right : ∀ i, r i = π.at r i) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (likely : α < (1 - x) ^ #{i | r i = false}) : f + (1 - f) * x ≤ U r := by
  have h := still_possible hU (ρ := fun g => if g then 1 else x) (fun g => by cases g <;> simp [x0, x1]) r (by
    refine likely.trans_eq ?_
    rw [chance, ← prod_const, prod_filter]
    refine prod_congr rfl fun i _ => ?_
    rw [← right i]
    cases r i <;> simp)
  simpa using h

/-- **The floor of `right_flags` is reached:** count each flagged output as bad, and check only cleared ones. -/
public theorem flags_reached (hn : 0 < n) {f α : ℝ} (f0 : 0 ≤ f) (f1 : f ≤ 1) (a0 : 0 < α) :
    Valid (G := Bool) (n := n) (fun _ _ => false) (fun g => if g then f else 1 - f) α
      fun r => if r = fun _ => false then f + (1 - f) * (1 - α ^ (1 / (n : ℝ))) else 1 := by
  intro ρ hρ
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have tot : ∑ g, (if g then f else 1 - f) * ρ g = f * ρ true + (1 - f) * ρ false := by simp
  have t1 : f * ρ true ≤ f := by nlinarith [(hρ true).2]
  have t2 : (1 - f) * ρ false ≤ 1 - f := by nlinarith [(hρ false).2]
  have clean : chance (G := Bool) (n := n) (fun _ _ => false) ρ (fun _ => false) = (1 - ρ false) ^ n := by
    calc _ = ∏ _i : Fin n, (1 - ρ false) := prod_congr rfl fun i _ => if_neg Bool.false_ne_true
      _ = _ := by simp
  refine (sum_eq_single_of_mem (fun _ => false) (mem_univ _) fun r _ hr => if_neg ?_).trans_le ?_
  · simp only [if_neg hr, tot]; linarith
  · split_ifs with h
    · simp only [if_true, tot] at h
      have h2 : 1 - α ^ (1 / (n : ℝ)) < ρ false := by
        by_contra hh
        nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hh) (sub_nonneg.2 f1)]
      rw [clean]
      calc (1 - ρ false) ^ n ≤ (α ^ (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ (by linarith [(hρ false).2]) (by linarith) n
        _ = α := by rw [← Real.rpow_natCast, ← Real.rpow_mul a0.le, one_div_mul_cancel n0, Real.rpow_one]
    · exact a0.le

end AISafetyAtlas.Knowledge.JudgeFloor

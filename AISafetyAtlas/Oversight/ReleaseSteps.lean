module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Floor.Semiring

import Mathlib.Tactic

/-!
# In what steps should an AI release grow from the first user to everybody?

A release has a fixed number of stages. In each stage more users get the system. Every user meets a harmful failure with an unknown chance `p`, at most `P`, and reports it with chance `q`.
The first report stops the release after its stage. A plan is judged by its worst case: the largest expected number of failures over all `p` up to `P`.

* `steady_growth` -- **a constant factor is safe for any number of users:** if the first stage has `a / (q P)` users and the total grows by a factor of at most `g`, the expected number of
  failures is at most `(a + (g - 1) (1 / ln g + 1 / e)) / q`. The number of users is not in this bound.
* `fixed_shares` -- **if the first stage is a fixed share `c` of all users,** the worst case is at least `c N P`, so it grows with the number of users.
* `few_stages` -- a floor for few stages: a plan with `m + 1` stages, `N` users and worst case `V` has `N + 1 ≤ max (V / P + 1) (1 / (q P)) * (1 + e q V) ^ m`.
* `any_stages`, `one_by_one` -- with any number of stages at least `(1 - (1 - q p) ^ N) / q` failures are expected. Releasing to one user after the other gives exactly that.
* `simple_near_best` -- **simple plans are near the best:** for each plan with worst case `V` there is a plan "start with `k`, then multiply by `g`" with as many stages and worst case at most
  `6 V + 4 / q`. The constants do not depend on the number of users, the number of stages or `P`.

So start with a number of users and not with a share. For a million users, `P = 1` and every failure reported, the four stages 1, 10, 50 and 100 percent have a worst case of at least 10,000
failures. With four stages too, a start of 14 users and a factor of 42 has about 16 (counted; the theorem gives 40). This depends on what is known: if one report in a hundred failures comes
in, that plan has about 1,600, and if tests have shown that `p` is at most 0.1 percent, the four shares have only about 10.

## Scope

* **All reports of a stage must be in before the next stage starts.** Late reports can make the worst case many times larger.
* The first report stops everything, however rare the failure is. So a system that is good enough may not get through. If some rate is acceptable, one must stop only on clearly more reports
  than this rate explains, and then these bounds change.
* If there are several kinds of failure, each with its own rate, the bounds add up.
* Every report is true, and users are alike. If the first users meet the failure less often than later ones, or if an attacker waits for the wide release, the bounds do not hold.
* This is for failures that can be counted and borne. If one failure is a catastrophe, no plan here is good enough: by `any_stages` almost `1 / q` failures are expected for large `N`.
* 6 and 4 are not the best constants.

## Provenance

Growth by a constant factor against an unknown scale is a classic idea of online algorithms. Methods for phased releases with a budget exist, for example Y. Li, J. Mao and I. Bojinov, *Balancing risk
and reward: an automated phased release strategy* (arXiv:2305.09626). Added here: the bounds on the worst expected number of failures (search record NC-020 in
`docs/provenance/formalization-search.json`).
-/


namespace AISafetyAtlas.Oversight.ReleaseSteps

open Finset Real

/-- Expected number of harmful failures in the first `T` stages. After stage `t` there are `S t` users in total. Each user meets a failure with chance `p` and reports it with chance `q`. A stage starts only if no report came
before it. -/
@[expose] public noncomputable def cost (q p : ℝ) (S : ℕ → ℕ) (T : ℕ) : ℝ := ∑ t ∈ range T, ((S (t + 1) : ℝ) - S t) * (p * (1 - q * p) ^ S t)

variable {q p P V : ℝ} {S : ℕ → ℕ} {N m : ℕ}

/-- The function `z e⁻ᶻ`, kept at its peak for `z ≤ 1`. -/
private noncomputable def cap (z : ℝ) : ℝ := if z ≤ 1 then exp (-1) else z * exp (-z)

private theorem le_peak (z : ℝ) : z * exp (-z) ≤ exp (-1) := by
  have h := add_one_le_exp (z - 1)
  calc z * exp (-z) ≤ exp (z - 1) * exp (-z) := mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

private theorem le_cap (z : ℝ) : z * exp (-z) ≤ cap z := by
  unfold cap; split_ifs
  · exact le_peak z
  · exact le_rfl

private theorem cap_anti {x y : ℝ} (h : x ≤ y) : cap y ≤ cap x := by
  unfold cap
  split_ifs with h1 h2 h2
  · exact le_rfl
  · linarith
  · exact le_peak y
  · have e := add_one_le_exp (y - x)
    have : y ≤ x * exp (y - x) := by nlinarith
    calc y * exp (-y) ≤ x * exp (y - x) * exp (-y) := mul_le_mul_of_nonneg_right this (exp_pos _).le
      _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

private theorem rising {x y : ℝ} (h : x ≤ y) (y1 : y ≤ 1) (y0 : 0 < y) : x * exp (-x) ≤ y * exp (-y) := by
  have e := add_one_le_exp (x - y)
  have : x ≤ y * exp (x - y) := by nlinarith
  calc x * exp (-x) ≤ y * exp (x - y) * exp (-x) := mul_le_mul_of_nonneg_right this (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

/-- Between `x` and `y` the function `z e⁻ᶻ` is nowhere below the smaller end. -/
private theorem area {x y : ℝ} (x0 : 0 < x) (h : x ≤ y) : (log y - log x) * min (x * exp (-x)) (y * exp (-y)) ≤ exp (-x) - exp (-y) := by
  set M := min (x * exp (-x)) (y * exp (-y)) with hM
  have conc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) fun z => log z - z := strictConcaveOn_log_Ioi.concaveOn.sub (convexOn_id (convex_Ioi 0))
  have as_exp : ∀ z, 0 < z → z * exp (-z) = exp (log z - z) := fun z hz => by rw [sub_eq_add_neg, exp_add, exp_log hz]
  have low : ∀ z ∈ Set.Icc x y, M ≤ z * exp (-z) := fun z hz => by
    have k := conc.ge_on_segment (Set.mem_Ioi.2 x0) (Set.mem_Ioi.2 (x0.trans_le h)) (by rw [segment_eq_Icc h]; exact hz : z ∈ segment ℝ x y)
    rw [as_exp z (x0.trans_le hz.1), hM, as_exp x x0, as_exp y (x0.trans_le h)]
    rcases min_le_iff.1 k with k | k
    · exact (min_le_left _ _).trans (exp_le_exp.2 k)
    · exact (min_le_right _ _).trans (exp_le_exp.2 k)
  have der : ∀ z, 0 < z → HasDerivAt (fun z => -exp (-z) - M * log z) (exp (-z) - M * z⁻¹) z := fun z hz => by
    have a : HasDerivAt (fun z => -exp (-z) - M * log z) (-(exp (-z) * -1) - M * z⁻¹) z := ((hasDerivAt_neg z).exp.neg).sub ((hasDerivAt_log hz.ne').const_mul M)
    exact a.congr_deriv (by ring)
  have mon : MonotoneOn (fun z => -exp (-z) - M * log z) (Set.Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y) (fun z hz => (der z (x0.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => ?_) fun z hz => ?_
    · rw [interior_Icc] at hz; exact (der z (x0.trans hz.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hz
      have z0 := x0.trans hz.1
      rw [(der z z0).deriv, sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ z0, mul_comm]
      exact low z ⟨hz.1.le, hz.2.le⟩
  have := mon (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h) h
  simp only at this
  linarith

private theorem step {x y g : ℝ} (x0 : 0 ≤ x) (h : x ≤ y) (hg : 1 < g) (hy : y ≤ g * x) :
    (y - x) * exp (-x) ≤ (g - 1) / log g * (exp (-x) - exp (-y)) + (g - 1) * (cap x - cap y) := by
  rcases x0.eq_or_lt with rfl | x0
  · have : y = 0 := by linarith
    subst this; simp
  have L := log_pos hg
  have y0 := x0.trans_le h
  -- the growth factor against its logarithm
  have sl : (y / x - 1) * log g ≤ (g - 1) * (log y - log x) := by
    have r1 : 1 ≤ y / x := (one_le_div x0).2 h
    have r2 : y / x ≤ g := (div_le_iff₀ x0).2 hy
    have c := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (one_pos.trans hg))
      (div_nonneg (sub_nonneg.2 r2) (sub_pos.2 hg).le) (div_nonneg (sub_nonneg.2 r1) (sub_pos.2 hg).le)
      (by rw [← add_div, div_eq_one_iff_eq (sub_pos.2 hg).ne']; ring)
    have g1 := (sub_pos.2 hg).ne'
    simp only [smul_eq_mul, log_one, mul_zero, zero_add] at c
    have e : (g - y / x) / (g - 1) * 1 + (y / x - 1) / (g - 1) * g = y / x := by field_simp; ring
    rw [e, log_div y0.ne' x0.ne', div_mul_eq_mul_div, div_le_iff₀ (sub_pos.2 hg)] at c
    linarith
  have mid : (log y - log x) * (x * exp (-x)) ≤ exp (-x) - exp (-y) + log g * (cap x - cap y) := by
    have a := area x0 h
    have lr : log y - log x ≤ log g := by
      rw [← log_div y0.ne' x0.ne']; exact log_le_log (div_pos y0 x0) ((div_le_iff₀ x0).2 hy)
    have l0 : 0 ≤ log y - log x := sub_nonneg.2 (log_le_log x0 h)
    have c0 := sub_nonneg.2 (cap_anti h)
    rcases le_or_gt (x * exp (-x)) (y * exp (-y)) with k | k
    · rw [min_eq_left k] at a
      linarith [mul_nonneg L.le c0]
    · rw [min_eq_right k.le] at a
      have y1 : ¬ y ≤ 1 := fun y1 => absurd (rising h y1 y0) (not_le.2 k)
      have cy : cap y = y * exp (-y) := if_neg y1
      have b : (log y - log x) * (x * exp (-x) - y * exp (-y)) ≤ log g * (cap x - cap y) :=
        mul_le_mul lr (by rw [cy]; linarith [le_cap x]) (sub_pos.2 k).le L.le
      linarith
  have fx : 0 ≤ x * exp (-x) := by positivity
  calc (y - x) * exp (-x) = (y / x - 1) * (x * exp (-x)) := by field_simp
    _ ≤ (g - 1) * (log y - log x) / log g * (x * exp (-x)) := mul_le_mul_of_nonneg_right ((le_div_iff₀ L).2 sl) fx
    _ = (g - 1) / log g * ((log y - log x) * (x * exp (-x))) := by ring
    _ ≤ (g - 1) / log g * (exp (-x) - exp (-y) + log g * (cap x - cap y)) := mul_le_mul_of_nonneg_left mid (div_nonneg (sub_pos.2 hg).le L.le)
    _ = _ := by field_simp

/-- **A constant factor is safe for any number of users.** -/
public theorem steady_growth (q0 : 0 < q) (q1 : q ≤ 1) (p0 : 0 < p) (pP : p ≤ P) (P1 : P ≤ 1) (start : S 0 = 0) (mono : Monotone S) {a g : ℝ} (hg : 1 < g) (first : q * P * S 1 ≤ a)
    (grow : ∀ t, 1 ≤ t → (S (t + 1) : ℝ) ≤ g * S t) (T : ℕ) : q * cost q p S T ≤ a + (g - 1) * (1 / log g + exp (-1)) := by
  have qp0 : 0 < q * p := mul_pos q0 p0
  have qp1 : q * p ≤ 1 := mul_le_one₀ q1 p0.le (pP.trans P1)
  have L := log_pos hg
  have g1 := sub_pos.2 hg
  have cap0 : ∀ z, 0 ≤ z → 0 ≤ cap z := fun z hz => (mul_nonneg hz (exp_pos _).le).trans (le_cap z)
  have a1 : q * p * S 1 ≤ a := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pP q0.le) (Nat.cast_nonneg _)).trans first
  have a0 : 0 ≤ a := (by positivity : 0 ≤ q * p * (S 1 : ℝ)).trans a1
  have key : ∀ T, q * cost q p S (T + 1) ≤ a + (g - 1) / log g * (1 - exp (-(q * p * S (T + 1)))) + (g - 1) * (exp (-1) - cap (q * p * S (T + 1))) := by
    intro T
    induction T with
    | zero =>
      have e : q * cost q p S (0 + 1) = q * p * S 1 := by simp [cost, start]; ring
      have b : exp (-(q * p * S 1)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      have c : cap (q * p * S 1) ≤ exp (-1) := by
        have := cap_anti (x := 0) (y := q * p * S 1) (by positivity)
        rwa [show cap 0 = exp (-1) from if_pos zero_le_one] at this
      rw [e, zero_add]
      have := mul_nonneg (div_nonneg g1.le L.le) (sub_nonneg.2 b)
      have := mul_nonneg g1.le (sub_nonneg.2 c)
      linarith
    | succ T ih =>
      have s := step (x := q * p * S (T + 1)) (y := q * p * S (T + 1 + 1)) (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast mono (Nat.le_succ _)) qp0.le) hg
        (by have := mul_le_mul_of_nonneg_left (grow (T + 1) (by omega)) qp0.le; linarith)
      have pw : (1 - q * p) ^ S (T + 1) ≤ exp (-(q * p * S (T + 1))) := by
        calc _ ≤ exp (-(q * p)) ^ S (T + 1) := pow_le_pow_left₀ (sub_nonneg.2 qp1) (one_sub_le_exp_neg _) _
          _ = _ := by rw [← exp_nat_mul]; congr 1; ring
      have up : (0 : ℝ) ≤ (S (T + 1 + 1) : ℝ) - S (T + 1) := sub_nonneg.2 (by exact_mod_cast mono (Nat.le_succ _))
      have e : q * cost q p S (T + 1 + 1) = q * cost q p S (T + 1) + (q * p * S (T + 1 + 1) - q * p * S (T + 1)) * (1 - q * p) ^ S (T + 1) := by
        rw [cost, sum_range_succ, ← cost]; ring
      have b := mul_le_mul_of_nonneg_left pw (show 0 ≤ q * p * S (T + 1 + 1) - q * p * S (T + 1) by rw [← mul_sub]; exact mul_nonneg qp0.le up)
      rw [e]; linarith
  have extra : 0 ≤ (g - 1) * (1 / log g + exp (-1)) := by positivity
  cases T with
  | zero => simp only [cost, range_zero, sum_empty, mul_zero]; linarith
  | succ T =>
    refine (key T).trans ?_
    have := mul_nonneg (div_nonneg g1.le L.le) (exp_pos (-(q * p * S (T + 1)))).le
    have := mul_nonneg g1.le (cap0 (q * p * S (T + 1)) (by positivity))
    have : (g - 1) * (1 / log g + exp (-1)) = (g - 1) / log g + (g - 1) * exp (-1) := by ring
    linarith

private theorem stage_le (qp1 : q * p ≤ 1) (p0 : 0 < p) (mono : Monotone S) {t T : ℕ} (ht : t < T) :
    ((S (t + 1) : ℝ) - S t) * (p * (1 - q * p) ^ S t) ≤ cost q p S T :=
  single_le_sum (f := fun t => ((S (t + 1) : ℝ) - S t) * (p * (1 - q * p) ^ S t))
    (fun i _ => mul_nonneg (sub_nonneg.2 (by exact_mod_cast mono (Nat.le_succ i))) (mul_nonneg p0.le (pow_nonneg (sub_nonneg.2 qp1) _))) (mem_range.2 ht)

private theorem still_likely (s : ℕ) {z : ℝ} (hz : z * (s + 1) ≤ 1) : exp (-1) ≤ (1 - z) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | h
  · simp
  have s0 : (0 : ℝ) < s := by exact_mod_cast h
  have a := add_one_le_exp (1 / (s : ℝ))
  have b : exp (-(1 / (s : ℝ))) ≤ 1 - z := by
    rw [exp_neg]
    refine (inv_anti₀ (by positivity) a).trans ?_
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have e : (1 - z) * (1 / (s : ℝ) + 1) = (s + 1 - z * (s + 1)) / s := by field_simp; ring
    rw [e, le_div_iff₀ s0]; linarith
  calc exp (-1) = exp (-(1 / (s : ℝ))) ^ s := by rw [← exp_nat_mul]; congr 1; field_simp
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le b s

/-- **A floor for few stages.** `V` is the worst case of the plan. -/
public theorem few_stages (q0 : 0 < q) (q1 : q ≤ 1) (P0 : 0 < P) (P1 : P ≤ 1) (start : S 0 = 0) (mono : Monotone S) (all : S (m + 1) = N) (worst : ∀ p, 0 < p → p ≤ P → cost q p S (m + 1) ≤ V) :
    (N : ℝ) + 1 ≤ max (V / P + 1) (1 / (q * P)) * (1 + exp 1 * (q * V)) ^ m := by
  have qP : 0 < q * P := mul_pos q0 P0
  have first : (S 1 : ℝ) ≤ V / P := by
    have h := (stage_le (t := 0) (mul_le_one₀ q1 P0.le P1) P0 mono (Nat.succ_pos m)).trans (worst P P0 le_rfl)
    simp only [zero_add, start, Nat.cast_zero, sub_zero, pow_zero, mul_one] at h
    exact (le_div_iff₀ P0).2 h
  have V0 : 0 ≤ V := by
    have h := (Nat.cast_nonneg (α := ℝ) (S 1)).trans first
    by_contra hn
    exact absurd h (not_le.2 (div_neg_of_neg_of_pos (not_le.1 hn) P0))
  have key : ∀ t, t ≤ m → max ((S (t + 1) : ℝ) + 1) (1 / (q * P)) ≤ max (V / P + 1) (1 / (q * P)) * (1 + exp 1 * (q * V)) ^ t := by
    intro t
    induction t with
    | zero => intro _; rw [pow_zero, mul_one]; exact max_le_max (by simpa using first) le_rfl
    | succ t ih =>
      intro ht
      have h := ih (by omega)
      set M := max ((S (t + 1) : ℝ) + 1) (1 / (q * P)) with hM
      have M1 : (S (t + 1) : ℝ) + 1 ≤ M := le_max_left _ _
      have M2 : 1 / (q * P) ≤ M := le_max_right _ _
      have M0 : 0 < M := lt_of_lt_of_le (by positivity) M1
      -- the failure chance that is worst for this stage
      have qz : q * (1 / (q * M)) = 1 / M := by field_simp
      have z0 : 0 < 1 / (q * M) := by positivity
      have zP : 1 / (q * M) ≤ P := by
        rw [div_le_iff₀ (by positivity)] at M2 ⊢; linarith
      have w := (stage_le (t := t + 1) (T := m + 1) (q := q) (p := 1 / (q * M)) (mul_le_one₀ q1 z0.le (zP.trans P1)) z0 mono (by omega)).trans (worst _ z0 zP)
      have l := still_likely (S (t + 1)) (z := q * (1 / (q * M))) (by rw [qz, div_mul_eq_mul_div, one_mul]; exact (div_le_one M0).2 M1)
      have up : (0 : ℝ) ≤ (S (t + 1 + 1) : ℝ) - S (t + 1) := sub_nonneg.2 (by exact_mod_cast mono (Nat.le_succ _))
      have w2 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l z0.le) up).trans w
      have new : (S (t + 1 + 1) : ℝ) - S (t + 1) ≤ exp 1 * (q * V) * M := by
        have e : (S (t + 1 + 1) : ℝ) - S (t + 1) = ((S (t + 1 + 1) : ℝ) - S (t + 1)) * (1 / (q * M) * exp (-1)) * (exp 1 * (q * M)) := by
          rw [exp_neg]; field_simp
        rw [e]
        exact (mul_le_mul_of_nonneg_right w2 (by positivity)).trans_eq (by ring)
      have pos : 0 ≤ exp 1 * (q * V) * M := by positivity
      calc _ ≤ M * (1 + exp 1 * (q * V)) := max_le (by linarith) (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have := (le_max_left _ _).trans (key m le_rfl)
  rwa [all] at this

/-- **A floor for any number of stages.** -/
public theorem any_stages (q0 : 0 < q) (q1 : q ≤ 1) (p0 : 0 < p) (p1 : p ≤ 1) (start : S 0 = 0) (mono : Monotone S) (all : S (m + 1) = N) : 1 - (1 - q * p) ^ N ≤ q * cost q p S (m + 1) := by
  have qp1 : q * p ≤ 1 := mul_le_one₀ q1 p0.le p1
  have qp0 : 0 < q * p := mul_pos q0 p0
  have key : ∀ T, 1 - (1 - q * p) ^ S T ≤ q * cost q p S T := by
    intro T
    induction T with
    | zero => simp [cost, start]
    | succ T ih =>
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (mono (Nat.le_succ T))
      have b := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(q * p) by linarith) d
      have e : q * cost q p S (T + 1) = q * cost q p S T + d * (q * p) * (1 - q * p) ^ S T := by
        rw [cost, sum_range_succ, ← cost, show S (T + 1) = S T + d from hd]; push_cast; ring
      rw [e, show S (T + 1) = S T + d from hd, pow_add]
      have c := mul_le_mul_of_nonneg_left b (pow_nonneg (sub_nonneg.2 qp1) (S T))
      rw [← sub_eq_add_neg] at c
      nlinarith
  have := key (m + 1)
  rwa [all] at this

/-- One user after the other reaches this floor. -/
public theorem one_by_one (N : ℕ) : q * cost q p (fun t => t) N = 1 - (1 - q * p) ^ N := by
  induction N with
  | zero => simp [cost]
  | succ N ih =>
    have e : cost q p (fun t => t) (N + 1) = cost q p (fun t => t) N + p * (1 - q * p) ^ N := by simp [cost, sum_range_succ]
    rw [e, mul_add, ih, pow_succ]; ring

/-- **Fixed shares.** If the first stage is the share `c` of all users, the worst case is at least `c N P`. -/
public theorem fixed_shares {c : ℝ} (q1 : q ≤ 1) (P0 : 0 < P) (P1 : P ≤ 1) (start : S 0 = 0) (mono : Monotone S) (share : c * N ≤ S 1) (worst : ∀ p, 0 < p → p ≤ P → cost q p S (m + 1) ≤ V) :
    c * N * P ≤ V := by
  have h := (stage_le (t := 0) (mul_le_one₀ q1 P0.le P1) P0 mono (Nat.succ_pos m)).trans (worst P P0 le_rfl)
  simp only [zero_add, start, Nat.cast_zero, sub_zero, pow_zero, mul_one] at h
  exact (mul_le_mul_of_nonneg_right share P0.le).trans h

/-- The plan that starts with `k` users and then multiplies the total by `g`, until all `N` users are reached. -/
@[expose] public def simple (N k g : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => min N (k * g ^ t)

/-- **Simple plans are near the best.** For each plan there is a simple one with as many stages that reaches all users, and has a worst case of at most `6 V + 4 / q`. -/
public theorem simple_near_best (q0 : 0 < q) (q1 : q ≤ 1) (P0 : 0 < P) (P1 : P ≤ 1) (start : S 0 = 0) (mono : Monotone S) (all : S (m + 1) = N) (worst : ∀ p, 0 < p → p ≤ P → cost q p S (m + 1) ≤ V) :
    ∃ k g : ℕ, simple N k g (m + 1) = N ∧ ∀ p, 0 < p → p ≤ P → cost q p (simple N k g) (m + 1) ≤ 6 * V + 4 / q := by
  have qP : 0 < q * P := mul_pos q0 P0
  have qP1 : q * P ≤ 1 := mul_le_one₀ q1 P0.le P1
  have V0 : 0 ≤ V := by
    have h := (any_stages q0 q1 P0 P1 start mono all).trans (mul_le_mul_of_nonneg_left (worst P P0 le_rfl) q0.le)
    have : (1 - q * P) ^ N ≤ 1 := pow_le_one₀ (sub_nonneg.2 qP1) (by linarith)
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ q * V) q0
  have floor := few_stages q0 q1 P0 P1 start mono all worst
  set K := max (V / P + 1) (1 / (q * P)) with hK
  set v := q * V with hv
  have v0 : 0 ≤ v := mul_nonneg q0.le V0
  have K0 : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let k := ⌈K⌉₊
  let g := max 2 ⌈1 + exp 1 * v⌉₊
  have hk : K ≤ k := Nat.le_ceil K
  have hk' : (k : ℝ) < K + 1 := Nat.ceil_lt_add_one K0.le
  have ev : 0 ≤ exp 1 * v := by positivity
  have hg : 1 + exp 1 * v ≤ g := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have g2 : 2 ≤ g := le_max_left _ _
  have hg' : (g : ℝ) - 1 ≤ 1 + exp 1 * v := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 1 + exp 1 * v by linarith)
    have : (g : ℝ) ≤ 2 + exp 1 * v := by
      simp only [g]; push_cast; exact max_le (by linarith) (by linarith)
    linarith
  have g2' : (2 : ℝ) ≤ g := by exact_mod_cast g2
  refine ⟨k, g, ?_, ?_⟩
  · refine min_eq_left ?_
    have : (N : ℝ) ≤ k * (g : ℝ) ^ m := by
      have := mul_le_mul hk (pow_le_pow_left₀ (by linarith) hg m) (by positivity) (by positivity)
      linarith
    exact_mod_cast this
  · intro p p0 pP
    have smono : Monotone (simple N k g) := monotone_nat_of_le_succ fun t => by
      cases t with
      | zero => exact Nat.zero_le _
      | succ t => exact min_le_min le_rfl (Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by omega) (Nat.le_succ t)))
    have first : q * P * (simple N k g 1 : ℝ) ≤ v + 2 := by
      have a : (simple N k g 1 : ℝ) ≤ K + 1 := by
        have : simple N k g 1 ≤ k := by simp [simple]
        exact (by exact_mod_cast this : (simple N k g 1 : ℝ) ≤ k).trans hk'.le
      have b : q * P * K ≤ v + 1 := by
        rw [hK, mul_max_of_nonneg _ _ qP.le]
        refine max_le ?_ ?_
        · have : q * P * (V / P + 1) = v + q * P := by rw [hv]; field_simp
          linarith
        · rw [mul_one_div_cancel qP.ne']; linarith
      have := mul_le_mul_of_nonneg_left a qP.le
      linarith
    have grow : ∀ t, 1 ≤ t → (simple N k g (t + 1) : ℝ) ≤ g * simple N k g t := fun t ht => by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
      have : simple N k g (t + 1 + 1) ≤ g * simple N k g (t + 1) := by
        change min N (k * g ^ (t + 1)) ≤ g * min N (k * g ^ t)
        rw [← Nat.mul_min_mul_left]
        exact min_le_min (Nat.le_mul_of_pos_left N (by omega)) (le_of_eq (by ring))
      exact_mod_cast this
    have h := steady_growth q0 q1 p0 pP P1 rfl smono (show (1 : ℝ) < g by linarith) first grow (m + 1)
    have l2 := log_two_gt_d9
    have il : 1 / log (g : ℝ) ≤ 1.443 := by
      have : log 2 ≤ log (g : ℝ) := log_le_log two_pos g2'
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have e1 := exp_one_lt_d9
    have e2 := exp_neg_one_lt_d9
    have c : (g - 1) * (1 / log (g : ℝ) + exp (-1)) ≤ (1 + 2.7182818286 * v) * 1.811 :=
      mul_le_mul (hg'.trans (by nlinarith)) (by linarith) (add_nonneg (one_div_nonneg.2 (log_nonneg (by linarith))) (exp_pos _).le) (by positivity)
    have : q * cost q p (simple N k g) (m + 1) ≤ 6 * v + 4 := by linarith
    have e : 6 * V + 4 / q = (6 * v + 4) / q := by rw [hv]; field_simp
    rw [e, le_div_iff₀ q0]; linarith

end AISafetyAtlas.Oversight.ReleaseSteps

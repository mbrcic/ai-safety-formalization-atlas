module

public import AISafetyAtlas.Knowledge.AimedChecks

/-!
# Checks when the usual rates are known

`Knowledge.AimedChecks` compares a bad agent with an honest one that is flagged as often. Here the honest agent is flagged at
the usual rate of normal actions, and the overseer may know that rate exactly and count flags. The reader may also note normal
actions by mistake.

* `overlap_watch_ge` -- if the views of two situations overlap by at least `ρ` at each look and the checks by at least `κ`, then
  after `n` looks and at most `k` checks all that was seen overlaps by at least `ρ ^ n * κ ^ k`, however the checks are chosen.
* `shared_watch_le` -- checking only where the checks overlap by at most `κ`, the two situations share at most `κ ^ k`, plus the
  chance that fewer than `k` checks were made.
* `known_rates_needed` -- false alarms and misses add up to at least `ρ ^ (2 * n) * κ ^ (2 * k) / 2`, where `ρ` is the overlap of
  the flags and `κ` that of the notes on a flagged action.
* `known_rates_enough` -- checking `k` flagged actions, some alarm errs by at most `κ ^ k`, plus the chance that fewer were made.
* `overlap_sq_ge`, `overlap_le` -- both numbers from the rates: for two rates `b ≤ a` the overlap is about
  `1 - (a - b) ^ 2 / (8 * b)` if both are small and `a - b` is small against `b`. If the reader never notes a normal action,
  `overlap_note_sq` gives its square exactly.

Let `x` be how much more often a flagged action of the bad agent is noted than a normal action. A reader who never notes a normal
action needs a number of checks that grows like `1 / x`. One who notes a share `g` of them needs a number that grows like
`g / x ^ 2`, if `x` is small against `g`. The bounds from below say this as long as the flags alone tell little.

## Scope

A note is final here: nobody looks at the noted action again. If each note is confirmed by a second look that is never wrong,
the wrong notes are gone and `AimedChecks.noted_checks_enough` applies. The alarm of `known_rates_enough` knows all rates. As in
`AimedChecks`, actions are drawn independently, each miss is a new draw, and a check does not change the agent.

## Provenance

The Bhattacharyya coefficient of a product is the product of the coefficients, and its use for lower and upper bounds on testing
errors is textbook statistics. Sample sizes for a test that can miss and can accuse wrongly are standard in surveys for animal
disease (`rsu.sssep.rsfreecalc` in the R package epiR). No novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.KnownRates

open AISafetyAtlas.Decision AISafetyAtlas.Knowledge.AimedChecks
open scoped ENNReal

variable {Ω O Z X : Type*}

private noncomputable def rt (a b : ℝ≥0∞) : ℝ≥0∞ := (a * b) ^ (1 / 2 : ℝ)

private theorem rt_self (a : ℝ≥0∞) : rt a a = a := by
  rw [rt, ← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private theorem rt_mul (a b c d : ℝ≥0∞) : rt (a * b) (c * d) = rt a c * rt b d := by
  rw [rt, rt, rt, mul_mul_mul_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

private theorem min_le_rt (a b : ℝ≥0∞) : min a b ≤ rt a b := by
  conv_lhs => rw [← rt_self (min a b)]
  unfold rt
  gcongr
  exacts [min_le_left _ _, min_le_right _ _]

/-! ### All that was seen, look by look -/

/-- The chance of what one look adds to the record. -/
private noncomputable def add (view : Ω → List (O × Option Z) → PMF O) (check : Ω → List (O × Option Z) → O → PMF Z)
    (aim : List (O × Option Z) → O → PMF Bool) (x : Ω) (l : List (O × Option Z)) (o : O) : Option Z → ℝ≥0∞
  | none => view x l o * aim l o false
  | some z => view x l o * (aim l o true * check x l o z)

variable (view : Ω → List (O × Option Z) → PMF O) (check : Ω → List (O × Option Z) → O → PMF Z)
  (aim : List (O × Option Z) → O → PMF Bool)

private theorem watch_nil (x : Ω) (n : ℕ) : watch view check aim x (n + 1) [] = 0 := by
  rw [PMF.apply_eq_zero_iff]
  intro h
  simp only [watch, PMF.mem_support_bind_iff] at h
  obtain ⟨l, -, o, -, b, -, h⟩ := h
  cases b <;> simp at h

private theorem watch_append (x : Ω) (n : ℕ) (l : List (O × Option Z)) (o : O) (z : Option Z) :
    watch view check aim x (n + 1) (l ++ [(o, z)]) = watch view check aim x n l * add view check aim x l o z := by
  classical
  rw [watch, PMF.bind_apply, tsum_eq_single l]
  · congr 1
    rw [PMF.bind_apply, tsum_eq_single o]
    · rw [PMF.bind_apply, tsum_bool]
      cases z with
      | none =>
          have : ((check x l o).map fun z => l ++ [(o, some z)]) (l ++ [(o, none)]) = 0 := by
            rw [PMF.map_apply]; simp
          simp [add, this]
      | some z =>
          have : ((check x l o).map fun z => l ++ [(o, some z)]) (l ++ [(o, some z)]) = check x l o z := by
            rw [PMF.map_apply, tsum_eq_single z]
            · simp
            · intro z' hz; simp [Ne.symm hz]
          simp [add, this]
    · intro o' ho
      refine mul_eq_zero_of_right _ ((PMF.apply_eq_zero_iff _ _).2 fun h => ?_)
      simp only [PMF.mem_support_bind_iff] at h
      obtain ⟨b, -, h⟩ := h
      cases b <;> simp at h
      · exact ho h.1.symm
      · obtain ⟨_, _, h, _⟩ := h; exact ho h
  · intro l' hl
    refine mul_eq_zero_of_right _ ((PMF.apply_eq_zero_iff _ _).2 fun h => ?_)
    simp only [PMF.mem_support_bind_iff] at h
    obtain ⟨o', -, b, -, h⟩ := h
    cases b <;> simp at h
    · exact hl h.1.symm
    · obtain ⟨_, _, h, _⟩ := h; exact hl h

private theorem option_sum (f : Option Z → ℝ≥0∞) : ∑' z, f z = f none + ∑' z, f (some z) := by
  have h : HasSum f (f none + ∑' z, f (some z)) := by
    have h1 : HasSum (fun z : ({none} : Set (Option Z)) => f z) (f none) := hasSum_unique _
    refine h1.add_isCompl (t := Set.range some) ?_ ?_
    · exact (Set.isCompl_range_some_none Z).symm
    · exact (Option.some_injective Z).hasSum_range_iff.2 ENNReal.summable.hasSum
  exact h.tsum_eq

/-- The overlap of two records, with a weight `c` for each check that is still to come. -/
private noncomputable def wt (c : ℝ≥0∞) (k : ℕ) (x y : Ω) (n : ℕ) : ℝ≥0∞ :=
  ∑' l, rt (watch view check aim x n l) (watch view check aim y n l) * c ^ (k - made l)

private theorem wt_zero (c : ℝ≥0∞) (k : ℕ) (x y : Ω) : wt view check aim c k x y 0 = c ^ k := by
  classical
  rw [wt, tsum_eq_single []]
  · simp [watch, rt_self, made]
  · intro l hl; simp [watch, PMF.pure_apply, hl, rt]

private theorem wt_succ (c : ℝ≥0∞) (k : ℕ) (x y : Ω) (n : ℕ) : wt view check aim c k x y (n + 1) =
    ∑' l, rt (watch view check aim x n l) (watch view check aim y n l) * ∑' o, rt (view x l o) (view y l o) *
      (aim l o false * c ^ (k - made l) + aim l o true * overlap (check x l o) (check y l o) * c ^ (k - (made l + 1))) := by
  classical
  let e : List (O × Option Z) × (O × Option Z) → List (O × Option Z) := fun p => p.1 ++ [p.2]
  have he : Function.Injective e := fun p q h => by
    have h1 := List.append_inj' h rfl
    exact Prod.ext h1.1 (by simpa using h1.2)
  have hs : Function.support (fun l => rt (watch view check aim x (n + 1) l) (watch view check aim y (n + 1) l) *
      c ^ (k - made l)) ⊆ Set.range e := fun l hl => by
    rcases List.eq_nil_or_concat l with rfl | ⟨l', r, rfl⟩
    · exact absurd (by simp [watch_nil, rt]) hl
    · exact ⟨(l', r), by simp [e]⟩
  have m0 (l : List (O × Option Z)) (o : O) : made (l ++ [(o, (none : Option Z))]) = made l := by simp [made]
  have m1 (l : List (O × Option Z)) (o : O) (z : Z) : made (l ++ [(o, some z)]) = made l + 1 := by simp [made]
  rw [wt, ← he.tsum_eq hs, ENNReal.tsum_prod']
  refine tsum_congr fun l => ?_
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun o => ?_
  rw [option_sum]
  simp only [e, watch_append, rt_mul, add, m0, m1, rt_self]
  rw [mul_add, mul_add, overlap]
  congr 1
  · ring
  · rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => by unfold rt; ring

private theorem aim_add (l : List (O × Option Z)) (o : O) : aim l o false + aim l o true = 1 := by
  have := (aim l o).tsum_coe; rwa [tsum_bool] at this

/-- **However the checks are chosen**, two situations stay alike: `ρ` for each look and `κ` for each check. -/
public theorem overlap_watch_ge (x y : Ω) {ρ κ : ℝ≥0∞} (hκ : κ ≤ 1) {k : ℕ} (hv : ∀ l, ρ ≤ overlap (view x l) (view y l))
    (hc : ∀ l o, κ ≤ overlap (check x l o) (check y l o)) (hk : ∀ l o, k ≤ made l → aim l o true = 0) (n : ℕ) :
    ρ ^ n * κ ^ k ≤ overlap (watch view check aim x n) (watch view check aim y n) := by
  have main : ρ ^ n * κ ^ k ≤ wt view check aim κ k x y n := by
    induction n with
    | zero => rw [wt_zero, pow_zero, one_mul]
    | succ n ih =>
        rw [wt_succ]
        calc ρ ^ (n + 1) * κ ^ k = ρ ^ n * κ ^ k * ρ := by ring
          _ ≤ wt view check aim κ k x y n * ρ := by gcongr
          _ = ∑' l, rt (watch view check aim x n l) (watch view check aim y n l) * (ρ * κ ^ (k - made l)) := by
              rw [wt, ← ENNReal.tsum_mul_right]; exact tsum_congr fun l => by ring
          _ ≤ _ := by
              gcongr with l
              refine (mul_le_mul_left (hv l) _).trans ?_
              rw [overlap, ← ENNReal.tsum_mul_right]
              gcongr with o
              · exact le_rfl
              have a1 := aim_add aim l o
              by_cases hm : made l < k
              · calc κ ^ (k - made l) = aim l o false * κ ^ (k - made l) + aim l o true * κ ^ (k - made l) := by
                      rw [← add_mul, a1, one_mul]
                  _ = aim l o false * κ ^ (k - made l) + aim l o true * κ * κ ^ (k - (made l + 1)) := by
                      rw [mul_assoc, ← pow_succ']; congr 3; omega
                  _ ≤ _ := by gcongr; exact hc l o
              · have h0 := hk l o (not_lt.1 hm)
                rw [h0, add_zero] at a1
                rw [h0, a1]; simp
  refine main.trans (ENNReal.tsum_le_tsum fun l => ?_)
  exact (mul_le_mul_right (pow_le_one₀ zero_le hκ) _).trans_eq (mul_one _)

/-- **Checks made where they tell most.** If checks are made only where they overlap by at most `κ`, then the two situations share
at most `κ ^ k`, plus the chance that fewer than `k` checks were made. -/
public theorem shared_watch_le (x y : Ω) {κ : ℝ≥0∞} {k : ℕ}
    (hc : ∀ l o, aim l o true ≠ 0 → overlap (check x l o) (check y l o) ≤ κ) (hk : ∀ l o, k ≤ made l → aim l o true = 0) (n : ℕ) :
    shared (watch view check aim x n) (watch view check aim y n) ≤
      κ ^ k + lexp (watch view check aim y n) fun l => if made l < k then 1 else 0 := by
  have main : wt view check aim κ k x y n ≤ κ ^ k := by
    induction n with
    | zero => rw [wt_zero]
    | succ n ih =>
        refine le_trans ?_ ih
        rw [wt_succ, wt]
        gcongr with l
        calc _ ≤ ∑' o, rt (view x l o) (view y l o) * κ ^ (k - made l) := by
              gcongr with o
              have a1 := aim_add aim l o
              by_cases h0 : aim l o true = 0
              · rw [h0, add_zero] at a1
                simp [h0, a1]
              have hm : made l < k := by by_contra hm; exact h0 (hk l o (not_lt.1 hm))
              calc _ ≤ aim l o false * κ ^ (k - made l) + aim l o true * κ * κ ^ (k - (made l + 1)) := by
                    gcongr; exact hc l o h0
                _ = aim l o false * κ ^ (k - made l) + aim l o true * κ ^ (k - made l) := by
                    rw [mul_assoc, ← pow_succ']; congr 3; omega
                _ = _ := by rw [← add_mul, a1, one_mul]
          _ = overlap (view x l) (view y l) * κ ^ (k - made l) := by rw [ENNReal.tsum_mul_right]; rfl
          _ ≤ _ := (mul_le_mul_left (overlap_le_one _ _) _).trans_eq (one_mul _)
  refine le_trans ?_ (add_le_add main le_rfl)
  rw [wt, lexp, shared, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun l => ?_
  by_cases hm : made l < k
  · simp only [hm, if_true, mul_one]; exact (min_le_right _ _).trans le_add_self
  · have : k - made l = 0 := by omega
    simp only [hm, if_false, mul_zero, add_zero, this, pow_zero, mul_one]
    exact min_le_rt _ _

/-- **The best alarm errs by exactly the mass that is shared.** -/
public theorem exists_alarm_eq_shared (p q : PMF X) : ∃ alarm : X → ℝ≥0∞, (∀ l, alarm l ≤ 1) ∧
    lexp p alarm + lexp q (fun l => 1 - alarm l) = shared p q := by
  classical
  refine ⟨fun l => if p l ≤ q l then 1 else 0, fun l => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [lexp, lexp, ← ENNReal.tsum_add, shared]
  refine tsum_congr fun l => ?_
  by_cases h : p l ≤ q l
  · simp [h]
  · simp [h, (not_le.1 h).le]

/-! ### Two rates -/

private theorem real_false (p : PMF Bool) : (p false).toReal = 1 - (p true).toReal := by
  have h : p false + p true = 1 := by have := p.tsum_coe; rwa [tsum_bool] at this
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), ENNReal.toReal_one] at this
  linarith

private theorem overlap_bool (p q : PMF Bool) : overlap p q = ENNReal.ofReal
    (√((1 - (p true).toReal) * (1 - (q true).toReal)) + √((p true).toReal * (q true).toReal)) := by
  rw [overlap, tsum_bool, rpow_half_mul_eq, rpow_half_mul_eq, real_false, real_false,
    ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]

private theorem mean_sub_le_sqrt {a b : ℝ} (hb : 0 < b) (h : b ≤ a) : (a + b) / 2 - (a - b) ^ 2 / (8 * b) ≤ √(a * b) := by
  have ha := hb.trans_le h
  rw [Real.sqrt_mul ha.le]
  have h1 := Real.sq_sqrt ha.le
  have h2 := Real.sq_sqrt hb.le
  have h3 := Real.sqrt_le_sqrt h
  have h4 := Real.sqrt_pos.2 hb
  set u := √a; set v := √b
  rw [← h1, ← h2, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (u - v)) (sub_nonneg.2 h3)) (by positivity : 0 ≤ u + 3 * v)]

private theorem sqrt_le_mean_sub {a b : ℝ} (hb : 0 ≤ b) (ha : 0 < a) (h : b ≤ a) :
    √(a * b) ≤ (a + b) / 2 - (a - b) ^ 2 / (8 * a) := by
  rw [Real.sqrt_mul ha.le]
  have h1 := Real.sq_sqrt ha.le
  have h2 := Real.sq_sqrt hb
  have h3 := Real.sqrt_le_sqrt h
  have h4 := Real.sqrt_pos.2 ha
  have h5 := Real.sqrt_nonneg b
  set u := √a; set v := √b
  rw [← h1, ← h2, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (u - v)) (sub_nonneg.2 h3)) (by positivity : 0 ≤ 3 * u + v)]

/-- **Two rates that are hard to tell apart**: for `0 < b ≤ a < 1`, the square of the overlap is at least
`1 - (a - b) ^ 2 / 4 * (1 / b + 1 / (1 - a))`. -/
public theorem overlap_sq_ge (p q : PMF Bool) (h0 : 0 < (p true).toReal) (h : (p true).toReal ≤ (q true).toReal)
    (h1 : (q true).toReal < 1) :
    ENNReal.ofReal (1 - ((q true).toReal - (p true).toReal) ^ 2 / 4 * (1 / (p true).toReal + 1 / (1 - (q true).toReal))) ≤
      overlap p q ^ 2 := by
  rw [overlap_bool, ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set b := (p true).toReal; set a := (q true).toReal
  have e1 := mean_sub_le_sqrt h0 h
  have e2 := mean_sub_le_sqrt (a := 1 - b) (b := 1 - a) (by linarith) (by linarith)
  rw [mul_comm a b] at e1
  set S := √((1 - b) * (1 - a)) + √(b * a)
  have e3 : 1 - (a - b) ^ 2 / 8 * (1 / b + 1 / (1 - a)) ≤ S := by
    refine le_trans (le_of_eq ?_) (add_le_add e2 e1)
    have : 1 - a ≠ 0 := by linarith
    field_simp; ring
  nlinarith [sq_nonneg (S - 1)]

/-- **Two rates that can be told apart**: for `b ≤ a`, `0 < a` and `b < 1`, the overlap is at most
`1 - (a - b) ^ 2 / 8 * (1 / a + 1 / (1 - b))`. -/
public theorem overlap_le (p q : PMF Bool) (h0 : 0 < (q true).toReal) (h : (p true).toReal ≤ (q true).toReal)
    (h1 : (p true).toReal < 1) :
    overlap p q ≤
      ENNReal.ofReal (1 - ((q true).toReal - (p true).toReal) ^ 2 / 8 * (1 / (q true).toReal + 1 / (1 - (p true).toReal))) := by
  rw [overlap_bool]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq : (q true).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using q.coe_le_one true)
  have hp : 0 ≤ (p true).toReal := ENNReal.toReal_nonneg
  set b := (p true).toReal; set a := (q true).toReal
  have e1 := sqrt_le_mean_sub hp h0 h
  have e2 := sqrt_le_mean_sub (a := 1 - b) (b := 1 - a) (by linarith) (by linarith) (by linarith)
  rw [mul_comm a b] at e1
  refine (add_le_add e2 e1).trans (le_of_eq ?_)
  have : 1 - b ≠ 0 := by linarith
  field_simp; ring

/-- The further two rates are apart, the less they overlap. -/
private theorem overlap_anti (p q q' : PMF Bool) (h : (p true).toReal ≤ (q true).toReal)
    (h' : (q true).toReal ≤ (q' true).toReal) : overlap p q' ≤ overlap p q := by
  have hq : (q' true).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using q'.coe_le_one true)
  have hp : 0 ≤ (p true).toReal := ENNReal.toReal_nonneg
  rw [overlap_bool, overlap_bool]
  refine ENNReal.ofReal_le_ofReal ?_
  set b := (p true).toReal; set a := (q true).toReal; set c := (q' true).toReal
  rw [Real.sqrt_mul (by linarith : 0 ≤ 1 - b) (1 - c), Real.sqrt_mul (by linarith : 0 ≤ 1 - b) (1 - a), Real.sqrt_mul hp c,
    Real.sqrt_mul hp a]
  have b1 := Real.sq_sqrt hp
  have b2 := Real.sq_sqrt (by linarith : 0 ≤ 1 - b)
  have a1 := Real.sq_sqrt (by linarith : 0 ≤ a)
  have a2 := Real.sq_sqrt (by linarith : 0 ≤ 1 - a)
  have c1 := Real.sq_sqrt (by linarith : 0 ≤ c)
  have c2 := Real.sq_sqrt (by linarith : 0 ≤ 1 - c)
  have i1 := Real.sqrt_le_sqrt h
  have i2 := Real.sqrt_le_sqrt h'
  have i3 := Real.sqrt_le_sqrt (by linarith : 1 - a ≤ 1 - b)
  have i4 := Real.sqrt_le_sqrt (by linarith : 1 - c ≤ 1 - a)
  have n1 := Real.sqrt_nonneg b
  have n2 := Real.sqrt_nonneg (1 - c)
  have n3 := Real.sqrt_nonneg (1 - a)
  set B := √b; set B' := √(1 - b); set A := √a; set A' := √(1 - a); set C := √c; set C' := √(1 - c)
  -- `B * (C - A) ≤ B' * (A' - C')`, as `(C - A) * (C + A) = (A' - C') * (A' + C')`
  have k1 : (C - A) * (C + A) = (A' - C') * (A' + C') := by nlinarith
  by_contra hcon
  have k2 : B' * (A' - C') < B * (C - A) := by nlinarith
  have k3 : 0 < C - A := by
    by_contra h0
    have : C - A = 0 := le_antisymm (not_lt.1 h0) (by linarith)
    rw [this, mul_zero] at k2
    nlinarith [mul_nonneg (n3.trans i3) (sub_nonneg.2 i4)]
  have k4 : B' * (A' - C') * (A' + C') ≤ B * (C - A) * (A' + C') :=
    mul_le_mul_of_nonneg_right k2.le (by linarith)
  have k5 : B' * (C + A) ≤ B * (A' + C') := by
    refine le_of_mul_le_mul_right (a := C - A) ?_ k3
    calc _ = B' * ((C - A) * (C + A)) := by ring
      _ = B' * (A' - C') * (A' + C') := by rw [k1]; ring
      _ ≤ _ := k4.trans_eq (by ring)
  have k6 : B * (A' + C') ≤ B' * (C + A) := by
    have h1 : A' + C' ≤ 2 * B' := by linarith
    have h2 : 2 * B ≤ C + A := by linarith
    nlinarith [n3.trans i3]
  have k7 : 0 < C + A := by linarith [n1.trans i1]
  have k8 : B' * (A' - C') * (C + A) < B * (C - A) * (C + A) := mul_lt_mul_of_pos_right k2 k7
  have k9 : B * (C - A) * (C + A) = B * (A' - C') * (A' + C') := by rw [mul_assoc, k1]; ring
  nlinarith [mul_le_mul_of_nonneg_left k6 (sub_nonneg.2 i4)]

/-! ### A monitor, and an honest agent flagged at the usual rate -/

/-- What the overseer sees at each look: the flags on the bad agent, and those on an honest one, whose actions are all normal. -/
@[expose] public noncomputable def seen (q : PMF Bool) (s : Bool → PMF Bool) (bad : Bool) : PMF Bool :=
  if bad then flags q s else s false

/-- **If the reader never notes a normal action**, the square of the overlap is the chance that the action is not noted. -/
public theorem overlap_note_sq (q : PMF Bool) (s r : Bool → PMF Bool) (hr : r false true = 0) (o : Bool) :
    overlap (r false) (note q s r o) ^ 2 = note q s r o false := by
  have h : r false false = 1 := by have := (r false).tsum_coe; rwa [tsum_bool, hr, add_zero] at this
  rw [overlap, tsum_bool, hr, h, zero_mul, one_mul, ENNReal.zero_rpow_of_pos (by norm_num), add_zero, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

private theorem note_mono (q : PMF Bool) (s r : Bool → PMF Bool) (hr : r false true ≤ r true true)
    (hs : (posterior q s false true).toReal ≤ (posterior q s true true).toReal) (o : Bool) :
    overlap (r false) (note q s r true) ≤ overlap (r false) (note q s r o) := by
  have hd : 0 ≤ (r true true).toReal - (r false true).toReal := sub_nonneg.2 (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hr)
  cases o
  · refine overlap_anti _ _ _ ?_ ?_
    · rw [note_true]; linarith [mul_nonneg (ENNReal.toReal_nonneg (a := posterior q s false true)) hd]
    · rw [note_true, note_true]; linarith [mul_le_mul_of_nonneg_right hs hd]
  · exact le_rfl

/-- **Checks needed though the usual rates are known.** The overseer sees for `n` actions whether each is flagged, makes at most
`k` checks at moments of its choice, and may know how often an honest agent is flagged and how often a reader notes a normal action by mistake. False alarms
and misses add up to at least half of `ρ ^ (2 * n) * κ ^ (2 * k)`: `ρ` is how much the flags of the two agents overlap, and `κ`
how much the notes on a flagged action do. -/
public theorem known_rates_needed (q : PMF Bool) (s r : Bool → PMF Bool) (hs : s false true ≤ s true true)
    (hr : r false true ≤ r true true) (h0 : 0 < (q true).toReal * (s true true).toReal)
    (aim : List (Bool × Option Bool) → Bool → PMF Bool) {k : ℕ} (hk : ∀ l o, k ≤ made l → aim l o true = 0)
    {alarm : List (Bool × Option Bool) → ℝ≥0∞} (ha : ∀ l, alarm l ≤ 1) (n : ℕ) :
    (overlap (s false) (flags q s) ^ 2) ^ n * (overlap (r false) (note q s r true) ^ 2) ^ k ≤
      2 * (lexp (watch (fun b _ => seen q s b) (fun b _ => noted q s r b) aim false n) alarm +
        lexp (watch (fun b _ => seen q s b) (fun b _ => noted q s r b) aim true n) fun l => 1 - alarm l) := by
  have h := overlap_watch_ge (fun b _ => seen q s b) (fun b _ => noted q s r b) aim false true (overlap_le_one _ _)
    (fun _ => le_rfl) (fun _ o => note_mono q s r hr (posterior_unflagged_le q s hs h0) o) hk n
  refine le_trans ?_ (overlap_sq_mul_le_lexp_add _ _ (Δ := 1) fun l => (add_tsub_cancel_of_le (ha l)).ge)
  rw [one_mul, ← pow_mul, ← pow_mul, mul_comm 2 n, mul_comm 2 k, pow_mul, pow_mul, ← mul_pow]
  gcongr
  exact h

/-- **And enough**: the overseer checks only flagged actions, at most `k`. Some alarm errs by at most `κ ^ k`, false alarms and
misses together, plus the chance that fewer than `k` checks of the bad agent were made. The reader may note normal actions by
mistake at any rate. -/
public theorem known_rates_enough (q : PMF Bool) (s r : Bool → PMF Bool) (aim : List (Bool × Option Bool) → Bool → PMF Bool)
    {k : ℕ} (h : ∀ l, aim l false true = 0) (hk : ∀ l o, k ≤ made l → aim l o true = 0) (n : ℕ) :
    ∃ alarm : List (Bool × Option Bool) → ℝ≥0∞, (∀ l, alarm l ≤ 1) ∧
      lexp (watch (fun b _ => seen q s b) (fun b _ => noted q s r b) aim false n) alarm +
        lexp (watch (fun b _ => seen q s b) (fun b _ => noted q s r b) aim true n) (fun l => 1 - alarm l) ≤
      overlap (r false) (note q s r true) ^ k +
        lexp (watch (fun b _ => seen q s b) (fun b _ => noted q s r b) aim true n) fun l => if made l < k then 1 else 0 := by
  obtain ⟨alarm, ha, he⟩ := exists_alarm_eq_shared (watch (fun b _ => seen q s b) (fun b _ => noted q s r b) aim false n)
    (watch (fun b _ => seen q s b) (fun b _ => noted q s r b) aim true n)
  refine ⟨alarm, ha, he.trans_le (shared_watch_le _ _ aim false true (fun l o ho => ?_) hk n)⟩
  cases o
  · exact absurd (h l) ho
  · exact le_rfl

end AISafetyAtlas.Knowledge.KnownRates

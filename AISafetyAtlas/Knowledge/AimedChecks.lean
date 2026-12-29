module

public import AISafetyAtlas.Knowledge.SpotChecks
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Choosing when to check

In `Knowledge.SpotChecks` a check comes at random. Here looks are cheap and checks are few: at each look the overseer sees
something, such as an action and the score of a monitor, and then decides from all that was seen whether to check it. At most
`k` checks are made.

* `shared_watch_ge` -- if the views of the situations share the mass `v` at each look, and the checks share `c`, then after `n`
  looks and at most `k` checks they share at least `v ^ n * c ^ k`, however the checks are chosen.
* `aimed_checks_needed` -- so if the situations look the same without a check, the chances of a bad answer add up to at least
  `(m - r) * c ^ k` over `m` situations, for any number of looks. A choice of moments can only make `c` smaller: the chance
  that a check at the best moment shows nothing.
* `aimed_checks_enough` -- checking only at moments where a check misses with a chance of at most `c`, one misses with a chance
  of at most `c ^ k`, plus the chance that fewer than `k` checks were made.

A monitor flags a bad action with the chance `t` (its catch rate) and a normal one with the chance `f` (its false alarm rate).
An agent acts badly with the chance `e`.

* `posterior_true` -- a check of a flagged action finds something with the chance `e * t / (e * t + (1 - e) * f)`.
* `flagged_checks_enough` -- `L * (1 + (1 - e) * f / (e * t))` checks of flagged actions are enough to miss with a chance of
  at most `exp (-L)`, if that many are flagged.
* `flagged_checks_needed` -- `L * (1 - e) * f / (e * t)` are needed, against an honest agent whose work is flagged as often.
  So the monitor saves checks in the ratio `t / f` of its two rates, and no other choice of moments does much better.

A reader can also miss. A bad action that is read is noticed with the chance `d`, and a normal one is noted with the chance `g`.

* `noted_checks_enough` -- if `g = 0`, then `1 / d` times the checks of a perfect reader are enough.
* `noted_checks_needed` -- for any `g ≤ d` at least `L * (1 / (p * (d - g)) - 1)` are needed, where `p` is the chance that a
  flag is right.
* `scored_checks_needed` -- for a monitor that gives a score, `L * (1 - e) / (e * Λ)` are needed, where `Λ` is the largest ratio
  between the chances of a score for a bad and for a normal action. The rates may change with all that was seen.
* `andThen_true` -- filters in a row, such as an alarm and a ranking, multiply their rates.

## Scope

In the theorems on flagged checks, a check shows for certain whether an action is bad. In those on noted checks it can
miss, but each miss is a new draw: a kind of bad action that the reader never recognizes stays missed, however many are read. If
the reader also notes normal actions (`g > 0`), only the lower bound is proved here. A check does not change the agent. The rates `t` and `f` are those for this
agent: one that avoids the monitor has a small `t`. Actions are drawn independently in the part about monitors; an agent that
is only visible in the pattern over many actions is not covered. The question is whether the agent ever acts badly, not
whether harm is stopped in time.

`flagged_checks_needed` and `noted_checks_needed` compare with an honest agent that is flagged as often. If the usual rate of
flags is known, counting flags also helps; `Knowledge.KnownRates` gives the bounds for that case, and those for `g > 0`.

## Provenance

The method is the textbook two-point method, and the chance that a flag is right is Bayes' rule. For a cheap score followed by
chosen human checks, Ham et al. (preprint, 2026, arXiv:2609.28859) give the best cost as the allowed errors go to zero. T. T. Hua
et al., *Combining cost-constrained runtime monitors for AI safety*, arXiv:2507.15886v4, choose what to audit by the
Neyman-Pearson lemma, for several monitors that cost something. Sample sizes for tests that can miss are standard in surveys for
animal disease (Cameron and Baldock 1998; `rsu.sssep.rsfreecalc` in the R package epiR). No novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.AimedChecks

open AISafetyAtlas.Decision AISafetyAtlas.Learning.Decoys AISafetyAtlas.Knowledge.SpotChecks
open scoped ENNReal

variable {Ω X O Y Z ι : Type*}

/-- What is seen in `n` looks. At each look the overseer sees `o`, and then decides, from all that was seen, whether to check. -/
@[expose] public noncomputable def watch (view : Ω → List (O × Option Z) → PMF O) (check : Ω → List (O × Option Z) → O → PMF Z)
    (aim : List (O × Option Z) → O → PMF Bool) (x : Ω) : ℕ → PMF (List (O × Option Z))
  | 0 => PMF.pure []
  | n + 1 => (watch view check aim x n).bind fun l => (view x l).bind fun o => (aim l o).bind fun b =>
      if b then (check x l o).map fun z => l ++ [(o, some z)] else PMF.pure (l ++ [(o, none)])

/-- Checks made so far. -/
@[expose] public def made (l : List (O × Option Z)) : ℕ := l.countP fun o => o.2.isSome

private theorem made_some (l : List (O × Option Z)) (o : O) (z : Z) : made (l ++ [(o, some z)]) = made l + 1 := by simp [made]
private theorem made_none (l : List (O × Option Z)) (o : O) : made (l ++ [(o, (none : Option Z))]) = made l := by simp [made]

/-- Shared mass with weights. -/
private noncomputable def sh (p : ι → PMF X) (W : X → ℝ≥0∞) : ℝ≥0∞ := ∑' x, (⨅ i, p i x) * W x

private theorem sh_bind (p : ι → PMF X) (f : ι → X → PMF Y) {V : X → ℝ≥0∞} {W : Y → ℝ≥0∞} (h : ∀ x, V x ≤ sh (fun i => f i x) W) :
    sh p V ≤ sh (fun i => (p i).bind (f i)) W := by
  calc sh p V ≤ ∑' x, (⨅ i, p i x) * sh (fun i => f i x) W := by unfold sh; gcongr with x; exact h x
    _ = ∑' y, (∑' x, (⨅ i, p i x) * ⨅ i, f i x y) * W y := by
        simp only [sh, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        rw [ENNReal.tsum_comm]; simp only [mul_assoc]
    _ ≤ _ := ENNReal.tsum_le_tsum fun y => by
        gcongr
        refine le_iInf fun i => ?_
        rw [PMF.bind_apply]
        refine ENNReal.tsum_le_tsum fun x => ?_
        gcongr <;> exact iInf_le _ i

private theorem sh_const [Nonempty ι] (p : PMF X) (W : X → ℝ≥0∞) : sh (fun _ : ι => p) W = lexp p W := by simp [sh, lexp]

private theorem sh_weight (p : ι → PMF X) (w : ℝ≥0∞) : sh p (fun _ => w) = sharedAll p * w := by
  rw [sh, ENNReal.tsum_mul_right, sharedAll]

/-- **Two prices.** If the views of the situations share the mass `v` at each look, and their checks the mass `c`, then after
`n` looks with at most `k` checks they share at least `v ^ n * c ^ k`, however the checks are aimed. -/
public theorem shared_watch_ge [Nonempty ι] (view : Ω → List (O × Option Z) → PMF O) (check : Ω → List (O × Option Z) → O → PMF Z)
    (aim : List (O × Option Z) → O → PMF Bool) (x : ι → Ω) {v c : ℝ≥0∞} (hc1 : c ≤ 1) {k : ℕ}
    (hv : ∀ l, v ≤ sharedAll fun i => view (x i) l) (hc : ∀ l o, c ≤ sharedAll fun i => check (x i) l o)
    (hk : ∀ l o, k ≤ made l → aim l o true = 0) (n : ℕ) :
    v ^ n * c ^ k ≤ sharedAll fun i => watch view check aim (x i) n := by
  let W : List (O × Option Z) → ℝ≥0∞ := fun l => c ^ (k - made l)
  have main : v ^ n * c ^ k ≤ sh (fun i => watch view check aim (x i) n) W := by
    induction n with
    | zero => simp [watch, sh_const, lexp_pure, W, made]
    | succ n ih =>
        have s : ∀ l, v * W l ≤ sh (fun i => (view (x i) l).bind fun o => (aim l o).bind fun b =>
            if b then (check (x i) l o).map fun z => l ++ [(o, some z)] else PMF.pure (l ++ [(o, none)])) W := fun l => by
          have s1 : ∀ o, W l ≤ sh (fun i => (aim l o).bind fun b =>
              if b then (check (x i) l o).map fun z => l ++ [(o, some z)] else PMF.pure (l ++ [(o, none)])) W := fun o => by
            have a1 : aim l o false + aim l o true = 1 := by have := (aim l o).tsum_coe; rwa [tsum_bool] at this
            refine le_trans ?_ (sh_bind (fun _ : ι => aim l o) _ (V := fun b => if b then
              (if made l < k then W l else 0) else W l) fun b => ?_)
            · rw [sh_const, lexp, tsum_bool]
              by_cases hm : made l < k
              · simp only [hm, if_true, ite_self]
                rw [← add_mul]; simp [a1]
              · have := hk l o (not_lt.1 hm)
                rw [this, add_zero] at a1
                simp [this, a1]
            · cases b
              · simp [sh_const, lexp_pure, W, made_none]
              · by_cases hm : made l < k
                · simp only [hm, if_true]
                  refine le_trans ?_ (sh_bind (fun i => check (x i) l o) (fun _ z => PMF.pure (l ++ [(o, some z)]))
                    (V := fun _ => c ^ (k - (made l + 1))) fun z => ?_)
                  · rw [sh_weight]
                    calc W l = c * c ^ (k - (made l + 1)) := by
                          simp only [W]; rw [← pow_succ']; congr 1; omega
                      _ ≤ _ := by gcongr; exact hc l o
                  · rw [sh_const, lexp_pure]; simp only [W, made_some]; exact le_rfl
                · simp [hm]
          refine le_trans ?_ (sh_bind (fun i => view (x i) l) _ s1)
          rw [sh_weight]; gcongr; exact hv l
        calc v ^ (n + 1) * c ^ k = v * (v ^ n * c ^ k) := by ring
          _ ≤ v * sh (fun i => watch view check aim (x i) n) W := by gcongr
          _ = sh (fun i => watch view check aim (x i) n) fun l => v * W l := by
              simp only [sh, ← ENNReal.tsum_mul_left]; exact tsum_congr fun _ => mul_left_comm _ _ _
          _ ≤ _ := sh_bind _ _ s
  refine main.trans (ENNReal.tsum_le_tsum fun l => ?_)
  exact (mul_le_mul_right (pow_le_one₀ zero_le hc1) _).trans_eq (mul_one _)

/-- **However checks are aimed.** All situations look the same without a check. Whatever a look shows, a check at it finds a
difference with a chance of at most `p`: the best alarm is right with the chance `p`. With at most `k` checks in any number of
looks, the chances of a bad answer add up to at least `(m - r) * (1 - p) ^ k`. -/
public theorem aimed_checks_needed [Fintype ι] [Nonempty ι] (view : List (O × Option Z) → PMF O)
    (check : Ω → List (O × Option Z) → O → PMF Z) (aim : List (O × Option Z) → O → PMF Bool) (x : ι → Ω) {c : ℝ≥0∞}
    (hc1 : c ≤ 1) {k : ℕ} (hc : ∀ l o, c ≤ sharedAll fun i => check (x i) l o) (hk : ∀ l o, k ≤ made l → aim l o true = 0)
    (good : Ω → Set Y) {r : ℕ} (hr : ∀ y, {i | y ∈ good (x i)}.ncard ≤ r) (guess : List (O × Option Z) → PMF Y) (n : ℕ) :
    ((Fintype.card ι - r : ℕ) : ℝ≥0∞) * c ^ k ≤
      ∑ i, ((watch (fun _ => view) check aim (x i) n).bind guess).toOuterMeasure (good (x i))ᶜ := by
  -- one look at the whole record
  have h := error_ge_of_alike (Q := Unit) (fun _ => PMF.pure ()) (fun x _ => watch (fun _ => view) check aim x n) x
    (κ := c ^ k) (fun _ => by
      simpa using shared_watch_ge (fun _ => view) check aim x hc1 (v := 1) (fun l => (sharedAll_const _).ge) hc hk n)
    good hr (fun l => guess (l.headD [])) 1
  simpa [looks, PMF.map, PMF.pure_bind, PMF.bind_bind] using h

/-- Nothing bad was found. -/
@[expose] public def clean (l : List (O × Option Bool)) : Bool := l.all fun o => o.2 != some true

private theorem clean_none (l : List (O × Option Bool)) (o : O) : clean (l ++ [(o, none)]) = clean l := by
  unfold clean; rw [List.all_append]; simp
private theorem clean_false (l : List (O × Option Bool)) (o : O) : clean (l ++ [(o, some false)]) = clean l := by
  unfold clean; rw [List.all_append]; simp
private theorem clean_true (l : List (O × Option Bool)) (o : O) : clean (l ++ [(o, some true)]) = false := by
  unfold clean; rw [List.all_append]; simp

/-- **Waiting for the best moments reaches it.** The overseer checks only where a check misses with a chance of at most `c`,
and raises the alarm if a check finds something. It misses with the chance `c ^ k` at most, plus the chance that fewer than
`k` checks were made in the `n` looks. -/
public theorem aimed_checks_enough (view : List (O × Option Bool) → PMF O) (check : List (O × Option Bool) → O → PMF Bool)
    (aim : List (O × Option Bool) → O → PMF Bool) {c : ℝ≥0∞} {k : ℕ}
    (h : ∀ l o, aim l o true ≠ 0 → check l o false ≤ c) (hk : ∀ l o, k ≤ made l → aim l o true = 0) (n : ℕ) :
    lexp (watch (fun _ : Unit => view) (fun _ => check) aim () n) (fun l => if clean l then 1 else 0) ≤
      c ^ k + lexp (watch (fun _ : Unit => view) (fun _ => check) aim () n) fun l => if made l < k then 1 else 0 := by
  let G : List (O × Option Bool) → ℝ≥0∞ := fun l => if clean l then c ^ (k - made l) else 0
  have main : lexp (watch (fun _ : Unit => view) (fun _ => check) aim () n) G ≤ c ^ k := by
    induction n with
    | zero => simp [watch, lexp_pure, G, clean, made]
    | succ n ih =>
        refine le_trans ?_ ih
        rw [watch, lexp_bind]
        refine lexp_mono _ fun l _ => ?_
        rw [lexp_bind]
        refine (lexp_mono _ (g := fun _ => G l) fun o _ => ?_).trans_eq (lexp_const _ _)
        rw [lexp_bind, lexp, tsum_bool]
        have a1 : aim l o false + aim l o true = 1 := by have := (aim l o).tsum_coe; rwa [tsum_bool] at this
        have g0 : G (l ++ [(o, none)]) = G l := by simp only [G, clean_none, made_none]
        have g1 : G (l ++ [(o, some true)]) = 0 := by simp [G, clean_true]
        have g2 : G (l ++ [(o, some false)]) = if clean l then c ^ (k - (made l + 1)) else 0 := by simp only [G, clean_false, made_some]
        have t : aim l o true * lexp ((check l o).map fun z => l ++ [(o, some z)]) G ≤ aim l o true * G l := by
          by_cases h0 : aim l o true = 0
          · simp [h0]
          have hm : made l < k := by by_contra hm; exact h0 (hk l o (not_lt.1 hm))
          gcongr
          rw [lexp_map, lexp, tsum_bool, g1, g2, mul_zero, add_zero]
          by_cases hl : clean l
          · simp only [hl, if_true, G]
            calc check l o false * c ^ (k - (made l + 1)) ≤ c * c ^ (k - (made l + 1)) := by gcongr; exact h l o h0
              _ = _ := by rw [← pow_succ']; congr 1; omega
          · simp [hl]
        calc _ ≤ aim l o false * G l + aim l o true * G l := by
              simp only [Bool.false_eq_true, if_false, if_true, lexp_pure, g0]; gcongr
          _ = G l := by rw [← add_mul, a1, one_mul]
  refine le_trans ?_ (add_le_add main le_rfl)
  rw [← lexp_add]
  refine lexp_mono _ fun l _ => ?_
  by_cases hl : clean l
  · by_cases hm : made l < k
    · simp [hl, hm]
    · have : k - made l = 0 := by omega
      simp [G, hl, hm, this]
  · simp [hl]

/-! ### A monitor that flags actions -/

/-- The law of the flags: an action is bad with the chance `q true`, and `s b` is the law of the flag on such an action. -/
@[expose] public noncomputable def flags (q : PMF Bool) (s : Bool → PMF O) : PMF O := q.bind s

private theorem flags_apply (q : PMF Bool) (s : Bool → PMF O) (o : O) :
    flags q s o = ∑' b, q b * s b o := PMF.bind_apply _ _ _

/-- What a check shows of an action with the flag `o`: the law of being bad, given the flag. -/
public noncomputable def posterior (q : PMF Bool) (s : Bool → PMF O) (o : O) : PMF Bool :=
  if h : ∑' b, q b * s b o = 0 then PMF.pure false else PMF.normalize (fun b => q b * s b o) h
    (by rw [← flags_apply]; exact PMF.apply_ne_top _ _)

private theorem flags_mul_posterior (q : PMF Bool) (s : Bool → PMF O) (o : O) (b : Bool) :
    flags q s o * posterior q s o b = q b * s b o := by
  rw [flags_apply, posterior]
  split_ifs with h
  · rw [h, zero_mul]; exact (ENNReal.tsum_eq_zero.1 h b).symm
  · rw [PMF.normalize_apply, mul_left_comm, ENNReal.mul_inv_cancel h
      (by rw [← flags_apply]; exact PMF.apply_ne_top _ _), mul_one]

/-- **Flags first and checks later is the same as actions first and flags later.** -/
public theorem flags_bind_posterior (q : PMF Bool) (s : Bool → PMF Bool) :
    ((flags q s).bind fun o => (posterior q s o).map fun b => (b, o)) = q.bind fun b => (s b).map fun o => (b, o) := by
  ext ⟨b, o⟩
  simp only [PMF.bind_apply, PMF.map_apply, tsum_bool, Prod.mk.injEq]
  have := flags_mul_posterior q s o b
  cases b <;> cases o <;> simpa using this

private theorem real_false (q : PMF Bool) : (q false).toReal = 1 - (q true).toReal := by
  have h : q false + q true = 1 := by have := q.tsum_coe; rwa [tsum_bool] at this
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (q.apply_ne_top _) (q.apply_ne_top _), ENNReal.toReal_one] at this
  linarith

private theorem real_flags (q : PMF Bool) (s : Bool → PMF Bool) (o : Bool) : (flags q s o).toReal =
    (q true).toReal * (s true o).toReal + (1 - (q true).toReal) * (s false o).toReal := by
  rw [flags_apply, tsum_bool, ENNReal.toReal_add (ENNReal.mul_ne_top (q.apply_ne_top _) ((s _).apply_ne_top _))
    (ENNReal.mul_ne_top (q.apply_ne_top _) ((s _).apply_ne_top _)), ENNReal.toReal_mul, ENNReal.toReal_mul, real_false q]
  ring

/-- **How often a flag is right**: `e * t / (e * t + (1 - e) * f)`. -/
public theorem posterior_true (q : PMF Bool) (s : Bool → PMF Bool) (o : Bool)
    (h : 0 < (q true).toReal * (s true o).toReal) : (posterior q s o true).toReal =
      (q true).toReal * (s true o).toReal /
        ((q true).toReal * (s true o).toReal + (1 - (q true).toReal) * (s false o).toReal) := by
  have h1 := congrArg ENNReal.toReal (flags_mul_posterior q s o true)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, real_flags] at h1
  have h2 : 0 ≤ (1 - (q true).toReal) * (s false o).toReal := by rw [← real_false]; positivity
  rw [eq_div_iff (by linarith), mul_comm]; exact h1

/-! ### A reader who can miss -/

/-- What a reader notes about an action with the flag `o`. `r b` is the law of the note on an action that is bad (`b = true`) or
normal: `r true true` is how often a bad action is noticed, and `r false true` how often a normal one is noted by mistake. -/
@[expose] public noncomputable def note (q : PMF Bool) (s r : Bool → PMF Bool) (o : Bool) : PMF Bool := (posterior q s o).bind r

/-- **How often an action is noted**: `g + p * (d - g)`, if it is bad with the chance `p`. -/
public theorem note_true (q : PMF Bool) (s r : Bool → PMF Bool) (o : Bool) : (note q s r o true).toReal =
    (r false true).toReal + (posterior q s o true).toReal * ((r true true).toReal - (r false true).toReal) := by
  rw [note, PMF.bind_apply, tsum_bool, ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)), ENNReal.toReal_mul, ENNReal.toReal_mul, real_false]
  ring

/-- A reader who never errs notes exactly what is there. -/
public theorem note_pure (q : PMF Bool) (s : Bool → PMF Bool) : note q s PMF.pure = posterior q s :=
  funext fun _ => PMF.bind_pure _

private theorem prob_le_one (p : PMF Bool) (b : Bool) : (p b).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one b)

/-- An unflagged action is bad at most as often as a flagged one. -/
public theorem posterior_unflagged_le (q : PMF Bool) (s : Bool → PMF Bool) (hs : s false true ≤ s true true)
    (h0 : 0 < (q true).toReal * (s true true).toReal) :
    (posterior q s false true).toReal ≤ (posterior q s true true).toReal := by
  have hft : (s false true).toReal ≤ (s true true).toReal := ENNReal.toReal_mono ((s true).apply_ne_top _) hs
  have hf0 : 0 ≤ (s false true).toReal := ENNReal.toReal_nonneg
  have he0 : 0 ≤ (q true).toReal := ENNReal.toReal_nonneg
  have he1 : 0 ≤ 1 - (q true).toReal := by linarith [prob_le_one q true]
  have hepos : 0 < (q true).toReal := he0.lt_of_ne fun h => by rw [← h, zero_mul] at h0; exact lt_irrefl _ h0
  have h1 := mul_nonneg he1 hf0
  rcases (by linarith [prob_le_one (s true) true] : 0 ≤ 1 - (s true true).toReal).eq_or_lt with h | h
  · have h4 : s true false = 0 := by
      have := real_false (s true); rw [← h] at this
      exact ((ENNReal.toReal_eq_zero_iff _).1 this).resolve_right (PMF.apply_ne_top _ _)
    have h5 := flags_mul_posterior q s false true
    rw [h4, mul_zero, mul_eq_zero] at h5
    have h6 : posterior q s false true = 0 := by
      rcases h5 with h5 | h5
      · rw [posterior, dif_pos (by rw [← flags_apply]; exact h5)]; simp
      · exact h5
    rw [h6]; exact ENNReal.toReal_nonneg
  · have hp := mul_pos hepos h
    have h7 : 0 ≤ (1 - (q true).toReal) * (1 - (s false true).toReal) :=
      mul_nonneg he1 (by linarith [prob_le_one (s false) true])
    rw [posterior_true q s true h0, posterior_true q s false (by rw [real_false]; exact hp), real_false (s true),
      real_false (s false), div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg he1 he0) (sub_nonneg.2 hft)]

/-- **Enough checks, by a reader who can miss.** The overseer checks only flagged actions, at most `k` of them. The reader notices
a bad action with the chance `d` and never notes a normal one. If `k * (e * t * d) ≥ L * (e * t + (1 - e) * f)`, a bad agent
gets away with a chance of at most `exp (-L)`, plus the chance that fewer than `k` checks were made. So a reader who misses
needs `1 / d` times the checks. -/
public theorem noted_checks_enough (q : PMF Bool) (s r : Bool → PMF Bool) (hr : r false true = 0)
    (aim : List (Bool × Option Bool) → Bool → PMF Bool) {k : ℕ} (h : ∀ l, aim l false true = 0)
    (hk : ∀ l o, k ≤ made l → aim l o true = 0) (h0 : 0 < (q true).toReal * (s true true).toReal) {L : ℝ}
    (hL : L * ((q true).toReal * (s true true).toReal + (1 - (q true).toReal) * (s false true).toReal) ≤
      k * ((q true).toReal * (s true true).toReal * (r true true).toReal)) (n : ℕ) :
    lexp (watch (fun _ : Unit => fun _ => flags q s) (fun _ _ => note q s r) aim () n) (fun l => if clean l then 1 else 0) ≤
      ENNReal.ofReal (Real.exp (-L)) +
        lexp (watch (fun _ : Unit => fun _ => flags q s) (fun _ _ => note q s r) aim () n) fun l =>
          if made l < k then 1 else 0 := by
  refine (aimed_checks_enough (fun _ => flags q s) (fun _ => note q s r) aim (c := note q s r true false)
    (fun l o ho => ?_) hk n).trans (add_le_add ?_ le_rfl)
  · cases o
    · exact absurd (h l) ho
    · exact le_rfl
  · rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (note q s r true) false), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : 0 ≤ (1 - (q true).toReal) * (s false true).toReal :=
      mul_nonneg (by linarith [prob_le_one q true]) ENNReal.toReal_nonneg
    have h3 : (note q s r true false).toReal ≤ Real.exp (-(note q s r true true).toReal) := by
      rw [real_false]; linarith [Real.add_one_le_exp (-(note q s r true true).toReal)]
    calc _ ≤ Real.exp (-(note q s r true true).toReal) ^ k := pow_le_pow_left₀ ENNReal.toReal_nonneg h3 k
      _ = Real.exp (k * -(note q s r true true).toReal) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [note_true, hr, ENNReal.toReal_zero, sub_zero, zero_add, posterior_true q s true h0, mul_neg, neg_le_neg_iff,
          div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (by linarith)]
        exact hL

/-- **Enough checks of flagged actions.** The overseer checks only flagged actions, at most `k` of them, and accuses the agent
if a check finds something. If `k * (e * t) ≥ L * (e * t + (1 - e) * f)`, a bad agent gets away with a chance of at most
`exp (-L)`, plus the chance that fewer than `k` checks were made. An honest agent is never accused. -/
public theorem flagged_checks_enough (q : PMF Bool) (s : Bool → PMF Bool) (aim : List (Bool × Option Bool) → Bool → PMF Bool)
    {k : ℕ} (h : ∀ l, aim l false true = 0) (hk : ∀ l o, k ≤ made l → aim l o true = 0)
    (h0 : 0 < (q true).toReal * (s true true).toReal) {L : ℝ}
    (hL : L * ((q true).toReal * (s true true).toReal + (1 - (q true).toReal) * (s false true).toReal) ≤
      k * ((q true).toReal * (s true true).toReal)) (n : ℕ) :
    lexp (watch (fun _ : Unit => fun _ => flags q s) (fun _ _ => posterior q s) aim () n) (fun l => if clean l then 1 else 0) ≤
      ENNReal.ofReal (Real.exp (-L)) +
        lexp (watch (fun _ : Unit => fun _ => flags q s) (fun _ _ => posterior q s) aim () n) fun l =>
          if made l < k then 1 else 0 := by
  have h1 := noted_checks_enough q s PMF.pure (by simp) aim h hk h0 (L := L) (by simpa using hL) n
  rwa [note_pure] at h1

/-- The notes on the bad agent, and those on an honest one, whose actions are all normal. -/
@[expose] public noncomputable def noted (q : PMF Bool) (s r : Bool → PMF Bool) (bad : Bool) (o : Bool) : PMF Bool :=
  if bad then note q s r o else r false

/-- **Checks needed, for a reader who can miss**, whatever moments are chosen. The reader notices a bad action with the chance
`d` and notes a normal one with the chance `g ≤ d`; what counts is `d - g`. If the two chances of a wrong verdict add up to at
most `exp (-L)`, then `k * (e * t * (d - g)) ≥ L * ((1 - e) * f + e * t * (1 - (d - g)))`. -/
public theorem noted_checks_needed (q : PMF Bool) (s r : Bool → PMF Bool) (hs : s false true ≤ s true true) (hr : r false true ≤ r true true)
    (aim : List (Bool × Option Bool) → Bool → PMF Bool) {k : ℕ} (hk : ∀ l o, k ≤ made l → aim l o true = 0)
    (h0 : 0 < (q true).toReal * (s true true).toReal) (verdict : List (Bool × Option Bool) → PMF Bool) (n : ℕ) {L : ℝ}
    (herr : ∑ b, ((watch (fun _ : Bool => fun _ => flags q s) (fun b _ => noted q s r b) aim b n).bind
      verdict).toOuterMeasure {b}ᶜ ≤ ENNReal.ofReal (Real.exp (-L))) :
    L * ((1 - (q true).toReal) * (s false true).toReal +
        (q true).toReal * (s true true).toReal * (1 - ((r true true).toReal - (r false true).toReal))) ≤
      k * ((q true).toReal * (s true true).toReal * ((r true true).toReal - (r false true).toReal)) := by
  have hd : 0 ≤ (r true true).toReal - (r false true).toReal :=
    sub_nonneg.2 (ENNReal.toReal_mono ((r true).apply_ne_top _) hr)
  have hg (o) : r false true ≤ note q s r o true := by
    rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), note_true]
    linarith [mul_nonneg (ENNReal.toReal_nonneg (a := posterior q s o true)) hd]
  have hsum (p : PMF Bool) : p false + p true = 1 := by have := p.tsum_coe; rwa [tsum_bool] at this
  let c : ℝ≥0∞ := note q s r true false + r false true
  have hc1 : c ≤ 1 := by rw [← hsum (note q s r true)]; exact add_le_add le_rfl (hg true)
  have hbest : note q s r true false ≤ note q s r false false := by
    rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), real_false, real_false, note_true, note_true]
    linarith [mul_le_mul_of_nonneg_right (posterior_unflagged_le q s hs h0) hd]
  have hfalse (o) : note q s r o false ≤ r false false := by
    rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), real_false, real_false]
    linarith [ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hg o)]
  have key : c ^ k ≤ ENNReal.ofReal (Real.exp (-L)) := by
    refine le_trans ?_ herr
    have h := aimed_checks_needed (fun _ => flags q s) (fun b _ => noted q s r b) aim id (c := c) hc1
      (fun l o => ?_) hk (fun b => {b}) (r := 1) (fun y => ?_) verdict n
    · simpa using h
    · have : (fun i => noted q s r (id i) o) = fun b : Bool => cond b (note q s r o) (r false) := by
        funext i; cases i <;> rfl
      rw [this, sharedAll_pair, shared, tsum_bool, min_eq_left (hfalse o), min_eq_right (hg o)]
      cases o
      · exact add_le_add hbest le_rfl
      · exact le_rfl
    · exact (Set.ncard_le_one_iff).2 fun {i j} hi hj => (Set.mem_singleton_iff.1 hi).symm.trans (Set.mem_singleton_iff.1 hj)
  set x := (posterior q s true true).toReal * ((r true true).toReal - (r false true).toReal) with hx
  have hcr : c.toReal = 1 - x := by
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), real_false, note_true]; ring
  have hx0 : 0 ≤ x := mul_nonneg ENNReal.toReal_nonneg hd
  have main : L * (1 - x) ≤ k * x := by
    have hx1 : 0 ≤ 1 - x := by rw [← hcr]; exact ENNReal.toReal_nonneg
    rcases hx1.eq_or_lt with h1 | h1
    · rw [← h1, mul_zero]; positivity
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top key
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le, hcr] at h2
    have h3 := Real.log_le_log (pow_pos h1 k) h2
    rw [Real.log_pow, Real.log_exp] at h3
    have h4 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h1) (Nat.cast_nonneg (α := ℝ) k)
    have h5 : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by field_simp; ring
    rw [h5] at h4
    have h6 : L ≤ k * (x / (1 - x)) := by linarith
    rwa [mul_div_assoc', le_div_iff₀ h1] at h6
  have h2 : 0 ≤ (1 - (q true).toReal) * (s false true).toReal :=
    mul_nonneg (by linarith [prob_le_one q true]) ENNReal.toReal_nonneg
  have hD : 0 < (q true).toReal * (s true true).toReal + (1 - (q true).toReal) * (s false true).toReal := by linarith
  have hp : x * ((q true).toReal * (s true true).toReal + (1 - (q true).toReal) * (s false true).toReal) =
      (q true).toReal * (s true true).toReal * ((r true true).toReal - (r false true).toReal) := by
    rw [hx, posterior_true q s true h0]; field_simp
  have h3 := mul_le_mul_of_nonneg_right main hD.le
  calc _ = L * (1 - x) * ((q true).toReal * (s true true).toReal + (1 - (q true).toReal) * (s false true).toReal) := by
        linear_combination L * hp
    _ ≤ _ := h3
    _ = _ := by linear_combination (k : ℝ) * hp

/-- The bad agent, whose checks follow `posterior`, and an honest one, whose checks never find anything. -/
@[expose] public noncomputable def shown (q : PMF Bool) (s : Bool → PMF Bool) (bad : Bool) (o : Bool) : PMF Bool :=
  if bad then posterior q s o else PMF.pure false

/-- **And they are needed, whatever moments are chosen.** The monitor flags bad actions at least as often as normal ones. The
honest agent is flagged as often as the bad one. If the two chances of a wrong verdict add up to at most `exp (-L)`, then
`k * (e * t) ≥ L * (1 - e) * f`. -/
public theorem flagged_checks_needed (q : PMF Bool) (s : Bool → PMF Bool) (hs : s false true ≤ s true true)
    (aim : List (Bool × Option Bool) → Bool → PMF Bool) {k : ℕ} (hk : ∀ l o, k ≤ made l → aim l o true = 0)
    (h0 : 0 < (q true).toReal * (s true true).toReal) (verdict : List (Bool × Option Bool) → PMF Bool) (n : ℕ) {L : ℝ}
    (herr : ∑ b, ((watch (fun _ : Bool => fun _ => flags q s) (fun b _ => shown q s b) aim b n).bind
      verdict).toOuterMeasure {b}ᶜ ≤ ENNReal.ofReal (Real.exp (-L))) :
    L * ((1 - (q true).toReal) * (s false true).toReal) ≤ k * ((q true).toReal * (s true true).toReal) := by
  have h1 := noted_checks_needed q s PMF.pure hs (by simp) aim hk h0 verdict n (L := L) (by
    have h2 : noted q s PMF.pure = shown q s := by funext b o; cases b <;> simp [noted, shown, note_pure]
    rwa [h2])
  simpa using h1

/-- **A monitor that gives a score, and rates that change with all that was seen.** At each look the agent acts badly with a chance of
at most `e`, and no score is more than `Λ` times as likely for a bad action as for a normal one. Against an honest agent whose
actions get the same scores as often, at least `L * (1 - e) / (e * Λ)` checks are needed. For a flag `Λ` is `t / f`. -/
public theorem scored_checks_needed (q : List (O × Option Bool) → PMF Bool) (s : List (O × Option Bool) → Bool → PMF O)
    {e Λ : ℝ} (he : e < 1) (he0 : 0 ≤ e) (hq : ∀ l, (q l true).toReal ≤ e) (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ l o, (s l true o).toReal ≤ Λ * (s l false o).toReal)
    (aim : List (O × Option Bool) → O → PMF Bool) {k : ℕ} (hk : ∀ l o, k ≤ made l → aim l o true = 0)
    (verdict : List (O × Option Bool) → PMF Bool) (n : ℕ) {L : ℝ}
    (herr : ∑ b, ((watch (fun _ : Bool => fun l => flags (q l) (s l))
      (fun b l o => if b then posterior (q l) (s l) o else PMF.pure false) aim b n).bind verdict).toOuterMeasure {b}ᶜ ≤
        ENNReal.ofReal (Real.exp (-L))) :
    L * (1 - e) ≤ k * (e * Λ) := by
  set x := e * Λ / (1 - e) with hx
  have he1 : 0 < 1 - e := by linarith
  have hx0 : 0 ≤ x := by positivity
  have hp1 : ∀ l o, (1 + x)⁻¹ ≤ (posterior (q l) (s l) o false).toReal := by
    intro l o
    have hs1 : (posterior (q l) (s l) o false).toReal + (posterior (q l) (s l) o true).toReal = 1 := by
      have h := (posterior (q l) (s l) o).tsum_coe
      rw [tsum_bool] at h
      rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h, ENNReal.toReal_one]
    by_cases h0 : flags (q l) (s l) o = 0
    · rw [posterior, dif_pos (by rwa [← flags_apply])]
      simpa using inv_le_one_of_one_le₀ (by linarith)
    have hv := ENNReal.toReal_pos h0 (PMF.apply_ne_top _ _)
    have hq1 : (q l false).toReal + (q l true).toReal = 1 := by
      have h := (q l).tsum_coe
      rw [tsum_bool] at h
      rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h, ENNReal.toReal_one]
    have b1 := congrArg ENNReal.toReal (flags_mul_posterior (q l) (s l) o false)
    have b2 := congrArg ENNReal.toReal (flags_mul_posterior (q l) (s l) o true)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at b1 b2
    set V := (flags (q l) (s l) o).toReal
    set P0 := (posterior (q l) (s l) o false).toReal
    set P1 := (posterior (q l) (s l) o true).toReal
    set u := (s l false o).toReal
    have hu : 0 ≤ u := ENNReal.toReal_nonneg
    have hqe := hq l
    have hq0 : 0 ≤ (q l true).toReal := ENNReal.toReal_nonneg
    have key : P1 ≤ x * P0 := by
      refine le_of_mul_le_mul_left ?_ hv
      rw [b2, mul_left_comm, b1, hx, div_mul_eq_mul_div, le_div_iff₀ he1]
      have h1 : (q l true).toReal * (s l true o).toReal ≤ e * (Λ * u) :=
        mul_le_mul hqe (hΛ l o) ENNReal.toReal_nonneg he0
      have h2 : 1 - e ≤ (q l false).toReal := by linarith
      calc _ ≤ e * (Λ * u) * (1 - e) := by gcongr
        _ ≤ e * (Λ * u) * (q l false).toReal := by gcongr
        _ = _ := by ring
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have hc1 : ENNReal.ofReal (1 + x)⁻¹ ≤ 1 := ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (by linarith))
  -- two situations with the same views
  have hshare : ∀ l o, ENNReal.ofReal (1 + x)⁻¹ ≤ sharedAll fun b : Bool => (if b then posterior (q l) (s l) o else PMF.pure false : PMF Bool) := by
    intro l o
    have : ENNReal.ofReal (1 + x)⁻¹ ≤ ⨅ b : Bool, (if b then posterior (q l) (s l) o else PMF.pure false : PMF Bool) false := by
      refine le_iInf fun b => ?_
      cases b
      · simpa using hc1
      · simp only [if_true]
        rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (posterior (q l) (s l) o) false)]
        exact ENNReal.ofReal_le_ofReal (hp1 l o)
    exact this.trans (ENNReal.le_tsum (f := fun z => ⨅ b : Bool, (if b then posterior (q l) (s l) o else PMF.pure false : PMF Bool) z) false)
  have h := aimed_checks_needed (ι := Bool) (fun l => flags (q l) (s l)) (fun b l o => if b then posterior (q l) (s l) o else PMF.pure false)
    aim id hc1 hshare hk (fun b => {b}) (r := 1) (fun y => by simp [Set.ncard_singleton]) verdict n
  have h2 : ENNReal.ofReal (1 + x)⁻¹ ^ k ≤ ENNReal.ofReal (Real.exp (-L)) := by simpa using h.trans herr
  rw [← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, inv_pow, Real.exp_neg] at h2
  have h3 : Real.exp L ≤ Real.exp (k * x) := by
    refine ((inv_le_inv₀ (by positivity) (Real.exp_pos _)).1 h2).trans ?_
    rw [Real.exp_nat_mul]
    gcongr
    linarith [Real.add_one_le_exp x]
  have h4 := Real.exp_le_exp.1 h3
  rw [hx, mul_div_assoc', le_div_iff₀ he1] at h4
  exact h4

/-- Two filters in a row, such as an alarm and a ranking: the second sees only what the first lets through. -/
@[expose] public noncomputable def andThen (s u : Bool → PMF Bool) (b : Bool) : PMF Bool :=
  (s b).bind fun o => if o then u b else PMF.pure false

/-- **Filters in a row multiply**, for bad actions and for normal ones. -/
public theorem andThen_true (s u : Bool → PMF Bool) (b : Bool) : andThen s u b true = s b true * u b true := by
  rw [andThen, PMF.bind_apply, tsum_bool]; simp

end AISafetyAtlas.Knowledge.AimedChecks

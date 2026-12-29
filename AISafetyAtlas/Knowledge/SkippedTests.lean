module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-!
# Can a loss of skill be shown if some people skip the test?

A fair coin decides for each person whether they practise with AI. Later all are asked to take a test without AI. Some skip it, and who skips may depend on how they would have done.

The `hidden` loss is what the skipped tests can cover up: people with access who skip and would have done badly, and people without access who skip and would have done well.

* `valid` -- **a lower bound for the loss that holds at all looks:** count each skipped test with access as a full score and each skipped test without access as zero. The chance that the
  bound is EVER above the true loss is at most `α`, whoever skips and however the effect changes with time.
* `same_data` -- **no study can show the hidden part:** there is a second world with exactly the same data, in which the loss is smaller by all of the hidden part. `no_rule`: so each
  alarm, by whatever rule, is as likely there.
* `found` -- **the rest is found:** if the loss without its hidden part is larger than the margin `m` by `g`, then after `n ≥ 4 log (1 / α) / g²` people the bound is above the margin,
  except with a chance of at most `exp (-n g² / 32)`.

So beyond some size more people do not help. If the true loss is at most the margin plus its hidden part, the study cannot show that it is above the margin with any number of people, and
the money belongs into follow-up. The hidden loss is at most the SUM of the shares that skip in the two groups. Equal shares in both groups are no protection.

## Scope

* The coin is fair, one for each person, and independent of everything before. Other chances of access are not covered.
* Scores lie in `[0, 1]`. The next person's scores and choice to skip may depend on all earlier coins, and are fixed before their own coin falls.
* The loss is the sum over the people in the study. It is about the score at the time of the test and says nothing about a lasting loss.
* The constants 4 and 32 are not the best ones. `l` is fixed in advance and fits a planned number of people.
* `same_data` allows that all who skip with access would have had a full score. Where that can be excluded, more can be shown.

## Provenance

The worst case for missing data and the bound for all looks (J. Ville) are known tools. The worst case for missing data is that of C. Manski's bounds. A short search found no study of skill loss that uses them with a bound for all looks; no novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.SkippedTests

/-- What happens to the next person, given the coins so far (the newest first). -/
public structure World where
  /-- the score if the person has access to AI in practice -/
  access : List Bool → ℝ
  /-- the score if the person practises without AI -/
  without : List Bool → ℝ
  /-- whether the person takes the test after practice with access -/
  shows : List Bool → Bool
  /-- whether the person takes the test after practice without AI -/
  shows' : List Bool → Bool
  access_mem : ∀ h, 0 ≤ access h ∧ access h ≤ 1
  without_mem : ∀ h, 0 ≤ without h ∧ without h ≤ 1

/-- What the study sees of the next person if the coin is `a` (`true` is access): the score, or nothing. -/
@[expose] public def World.seen (W : World) (a : Bool) (h : List Bool) : Option ℝ :=
  if a then (if W.shows h then some (W.access h) else none) else (if W.shows' h then some (W.without h) else none)

/-- The loss of the next person through access. -/
@[expose] public def World.loss (W : World) (h : List Bool) : ℝ := W.without h - W.access h

/-- The part of the loss that skipped tests can hide. -/
@[expose] public def World.hidden (W : World) (h : List Bool) : ℝ := (if W.shows h then 0 else 1 - W.access h) + (if W.shows' h then 0 else W.without h)

/-- The sum of `f` over all people so far. -/
@[expose] public def total (f : Bool → List Bool → ℝ) : List Bool → ℝ
  | [] => 0
  | a :: h => total f h + f a h

/-- The estimate of one person's loss from the data. -/
@[expose] public noncomputable def estimate (a : Bool) (s : Option ℝ) : ℝ := if a then -2 * (s.getD 1 - 1 / 2) else 2 * (s.getD 0 - 1 / 2)

/-- The lower bound for the summed loss after the coins `h`, from the data `s`. -/
@[expose] public noncomputable def bound (α l : ℝ) (s : Bool → List Bool → Option ℝ) (h : List Bool) : ℝ :=
  total (fun a h => estimate a (s a h)) h - Real.log (1 / α) / l - l / 2 * h.length

open Classical in
/-- The chance that `E` happens now or at one of the next `n` people. -/
@[expose] public noncomputable def ever (E : List Bool → Prop) : ℕ → List Bool → ℝ
  | 0, h => if E h then 1 else 0
  | n + 1, h => if E h then 1 else (ever E n (true :: h) + ever E n (false :: h)) / 2

open Classical in
/-- The chance that `E` holds after exactly `n` more people. -/
@[expose] public noncomputable def after (E : List Bool → Prop) : ℕ → List Bool → ℝ
  | 0, h => if E h then 1 else 0
  | n + 1, h => (after E n (true :: h) + after E n (false :: h)) / 2

/-- The inequality of Ville for fair coins: if `M` does not grow on average and is at least `1 / α` at each alarm, an alarm ever comes with chance at most `α M`. -/
private theorem ever_le {E : List Bool → Prop} {M : List Bool → ℝ} {α : ℝ} (a0 : 0 < α) (M0 : ∀ h, 0 ≤ M h) (fair : ∀ h, (M (true :: h) + M (false :: h)) / 2 ≤ M h)
    (alarm : ∀ h, E h → 1 / α ≤ M h) (n : ℕ) (h : List Bool) : ever E n h ≤ α * M h := by
  have yes : ∀ h, E h → 1 ≤ α * M h := fun h e => by
    have := mul_le_mul_of_nonneg_left (alarm h e) a0.le
    rwa [mul_one_div_cancel a0.ne'] at this
  induction n generalizing h with
  | zero =>
    rw [ever]; split_ifs with e
    · exact yes h e
    · exact mul_nonneg a0.le (M0 h)
  | succ n ih =>
    rw [ever]; split_ifs with e
    · exact yes h e
    · have := mul_le_mul_of_nonneg_left (fair h) a0.le
      linarith [ih (true :: h), ih (false :: h)]

/-- The same after exactly `n` more people. -/
private theorem after_le {E : List Bool → Prop} {M : List Bool → ℝ} (M0 : ∀ h, 0 ≤ M h) (fair : ∀ h, (M (true :: h) + M (false :: h)) / 2 ≤ M h)
    (n : ℕ) (h : List Bool) (miss : ∀ h' : List Bool, h'.length = h.length + n → E h' → 1 ≤ M h') : after E n h ≤ M h := by
  induction n generalizing h with
  | zero =>
    rw [after]; split_ifs with e
    · exact miss h rfl e
    · exact M0 h
  | succ n ih =>
    rw [after]
    have t := ih (true :: h) fun h' e => miss h' (by rw [e, List.length_cons]; omega)
    have f := ih (false :: h) fun h' e => miss h' (by rw [e, List.length_cons]; omega)
    linarith [fair h]

/-- How far the estimate is from the loss without its hidden part. -/
@[expose] public noncomputable def World.gap (W : World) (h : List Bool) : ℝ := total (fun a h => estimate a (W.seen a h)) h - total (fun _ h => W.loss h - W.hidden h) h

private theorem World.fair (W : World) (x : ℝ) (h : List Bool) :
    (Real.exp (x * W.gap (true :: h) - x ^ 2 / 2 * (true :: h).length) + Real.exp (x * W.gap (false :: h) - x ^ 2 / 2 * (false :: h).length)) / 2
      ≤ Real.exp (x * W.gap h - x ^ 2 / 2 * h.length) := by
  obtain ⟨d, d1, d2, e1, e2⟩ : ∃ d : ℝ, -1 ≤ d ∧ d ≤ 1 ∧ W.gap (true :: h) = W.gap h + d ∧ W.gap (false :: h) = W.gap h - d := by
    have p := W.access_mem h
    have q := W.without_mem h
    refine ⟨estimate true (W.seen true h) - (W.loss h - W.hidden h), ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [World.gap, total, estimate, World.seen, World.loss, World.hidden, if_true, Bool.false_eq_true, if_false]
      split_ifs <;> simp only [Option.getD_some, Option.getD_none] <;> linarith
  have c : Real.cosh (x * d) ≤ Real.exp (x ^ 2 / 2) := (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 (by
    have : d ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg x)]))
  rw [e1, e2, List.length_cons, List.length_cons]
  push_cast
  calc _ = Real.exp (x * W.gap h - x ^ 2 / 2 * h.length) * Real.exp (-(x ^ 2 / 2)) * Real.cosh (x * d) := by
        have a1 : Real.exp (x * (W.gap h + d) - x ^ 2 / 2 * (h.length + 1)) = Real.exp (x * W.gap h - x ^ 2 / 2 * h.length) * Real.exp (-(x ^ 2 / 2)) * Real.exp (x * d) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have a2 : Real.exp (x * (W.gap h - d) - x ^ 2 / 2 * (h.length + 1)) = Real.exp (x * W.gap h - x ^ 2 / 2 * h.length) * Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x * d)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [a1, a2, Real.cosh_eq]; ring
    _ ≤ Real.exp (x * W.gap h - x ^ 2 / 2 * h.length) * Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 2) := mul_le_mul_of_nonneg_left c (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private theorem World.hidden_nonneg (W : World) (h : List Bool) : 0 ≤ W.hidden h := by
  have p := W.access_mem h
  have q := W.without_mem h
  rw [World.hidden]; split_ifs <;> linarith

private theorem World.rest_le (W : World) (h : List Bool) : total (fun _ h => W.loss h - W.hidden h) h ≤ total (fun _ h => W.loss h) h := by
  induction h with
  | nil => exact le_rfl
  | cons a h ih => simp only [total]; linarith [W.hidden_nonneg h]

/-- **The bound holds at all looks.** -/
public theorem valid (W : World) {α l : ℝ} (a0 : 0 < α) (l0 : 0 < l) (n : ℕ) :
    ever (fun h => total (fun _ h => W.loss h) h < bound α l W.seen h) n [] ≤ α := by
  refine (ever_le (M := fun h => Real.exp (l * W.gap h - l ^ 2 / 2 * h.length)) a0 (fun _ => (Real.exp_pos _).le) (W.fair l) (fun h e => ?_) n []).trans_eq ?_
  · have r := W.rest_le h
    rw [bound] at e
    have g : Real.log (1 / α) / l + l / 2 * h.length ≤ W.gap h := by rw [World.gap]; linarith
    have k := mul_le_mul_of_nonneg_left g l0.le
    rw [mul_add, mul_div_cancel₀ _ l0.ne'] at k
    rw [← Real.log_le_iff_le_exp (one_div_pos.2 a0)]
    nlinarith
  · simp [World.gap, total]

/-- **The same data without the hidden loss.** -/
public theorem same_data (W : World) : ∃ W' : World, W'.seen = W.seen ∧ ∀ h, W'.loss h = W.loss h - W.hidden h := by
  refine ⟨⟨fun h => if W.shows h then W.access h else 1, fun h => if W.shows' h then W.without h else 0, W.shows, W.shows', fun h => ?_, fun h => ?_⟩, ?_, fun h => ?_⟩
  · split_ifs
    · exact W.access_mem h
    · norm_num
  · split_ifs
    · exact W.without_mem h
    · norm_num
  · funext a h
    simp only [World.seen]
    split_ifs <;> rfl
  · simp only [World.loss, World.hidden]
    split_ifs <;> ring

/-- **No rule finds the hidden loss.** `alarm` is any rule that uses the data. -/
public theorem no_rule (W : World) : ∃ W' : World, (∀ h, W'.loss h = W.loss h - W.hidden h) ∧
    ∀ (alarm : (Bool → List Bool → Option ℝ) → List Bool → Prop) (n : ℕ), ever (alarm W'.seen) n [] = ever (alarm W.seen) n [] := by
  obtain ⟨W', e, h⟩ := same_data W
  exact ⟨W', h, fun alarm n => by rw [e]⟩

/-- **The rest is found.** -/
public theorem found (W : World) {α g m : ℝ} (g0 : 0 < g) {n : ℕ} (big : 4 * Real.log (1 / α) ≤ n * g ^ 2)
    (rest : ∀ h : List Bool, h.length = n → n * (m + g) ≤ total (fun _ h => W.loss h - W.hidden h) h) :
    after (fun h => bound α g W.seen h ≤ n * m) n [] ≤ Real.exp (-(n * g ^ 2 / 32)) := by
  have key := after_le (E := fun h => bound α g W.seen h ≤ n * m)
    (M := fun h => Real.exp (-(n * g ^ 2 / 32)) * Real.exp (-(g / 4) * W.gap h - (-(g / 4)) ^ 2 / 2 * h.length)) (fun _ => by positivity)
    (fun h => by
      have := mul_le_mul_of_nonneg_left (W.fair (-(g / 4)) h) (Real.exp_pos (-(n * g ^ 2 / 32))).le
      linarith) n [] fun h len e => by
      have len' : h.length = n := by simpa using len
      have r := rest h len'
      simp only [bound, len'] at e
      have q : Real.log (1 / α) / g ≤ n * g / 4 := by
        rw [div_le_iff₀ g0]; nlinarith
      have gap : W.gap h ≤ -(n * g / 4) := by rw [World.gap]; linarith
      rw [← Real.exp_add, len']
      refine Real.one_le_exp ?_
      nlinarith [mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ g / 4)]
  refine key.trans_eq ?_
  simp [World.gap, total]

end AISafetyAtlas.Knowledge.SkippedTests

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Bounds.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# What it costs to reshape a model

A model `p` on finitely many outputs is changed to `q`. The cost is a relative entropy, and it matters in which direction: `reshape p q` is how much longer the addresses of the *old* outputs get on average, `reshape q p` is the mean gain in log-chance of the *new* ones.

**Making a rare output likely.**

* `raise_isLeast` -- the least cost on the new outputs of giving an event the chance `b` is that of two coins, `pair b a`, and `lift` attains it.
* `reshape_old_lift`, `pair_old_le` -- **staying good on old outputs does not guard against a rare one.** The same change costs at most `log (1 / (1 - b))` on the old outputs. That is one bit for `b = 1 / 2`, however rare the event was.
* `le_pair_new` -- **a limit on the new outputs guards against making a rare one common:** at least `b * log (1 / a) - log 2`.
* `pair_new_le`, `reverse_kl_tail_explosion` -- **but not against a rare one that stays rare.** The cost is at most `b * log (b / a)`, so under every positive limit some small chance can grow by any factor.
* `event_le_of_pointwise`, `max_div_iff_uniform_ratio` -- a limit on the ratio of the chances of each output guards against both, and is equivalent to bounding the ratio for every event.

**The cheapest way to move means.** `g` are features of the outputs, `θ` their strengths.

* `tilt_isLeast` -- tilting `p` by `exp (∑ i, θ i * g i)` is the cheapest way to reach its means of the features.
* `reshape_eq_tilt`, `dual_isGreatest` -- **the dual price.** This cost is the Legendre transform of the log of the partition sum.
* `hasDerivAt_mean` -- **how fast a mean moves is a covariance.** So features that vary little in the old model are hard to move.
* `mean_eq_of_cov_eq_zero` -- **what cannot be moved:** a sum of features without variance keeps its mean under every change on the same outputs.

## Scope

* Finitely many outputs, all with a positive chance in the old model. The cost is for one use; for text it is the cost of a whole output, or of one token.
* The results compare models as laws on outputs. They do not say how many weights or steps of training a change takes.

## Provenance

The least cost for given means is the information projection of I. Csiszár (1975), and the dual form is due to M. Donsker and S. Varadhan. T. Kwa and others, *Catastrophic Goodhart* (arXiv:2407.14503), Theorem 1, show for heavy-tailed rewards that the mean can grow without limit at almost no relative entropy on
the new outputs, by the same change to a rare event. Mathlib has tilted measures and the vendored TauCeti library has the Fenchel-Moreau theorem; for finitely many outputs neither is needed.
-/

namespace AISafetyAtlas.Learning.ReshapeCost

open Finset

variable {Ω : Type*} [Fintype Ω]

/-- The relative entropy of `q` to `p`, in nats. `reshape new old` is the mean extra log-chance of the new outputs, `reshape old new` the extra address that the old outputs get. -/
@[expose] public noncomputable def reshape (q p : Ω → ℝ) : ℝ := ∑ ω, q ω * Real.log (q ω / p ω)

private theorem term_ge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : x - y ≤ x * Real.log (x / y) := by
  rcases hx.eq_or_lt with rfl | h
  · simp [hy.le]
  · have := Real.log_le_sub_one_of_pos (div_pos hy h)
    have e : Real.log (x / y) = -Real.log (y / x) := by rw [← Real.log_inv, inv_div]
    have := mul_le_mul_of_nonneg_left this h.le
    rw [mul_sub, mul_div_cancel₀ _ h.ne'] at this
    rw [e]; linarith

/-- The cost is never negative. -/
public theorem reshape_nonneg {q p : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (hp : ∀ ω, 0 < p ω) (q1 : ∑ ω, q ω = 1) (p1 : ∑ ω, p ω = 1) : 0 ≤ reshape q p := by
  have := sum_le_sum fun ω (_ : ω ∈ univ) => term_ge (hq ω) (hp ω)
  rwa [sum_sub_distrib, q1, p1, sub_self] at this

private theorem reshape_self {q : Ω → ℝ} (hq : ∀ ω, 0 < q ω) : reshape q q = 0 := sum_eq_zero fun ω _ => by rw [div_self (hq ω).ne', Real.log_one, mul_zero]

private theorem reshape_change {q r p : Ω → ℝ} (hr : ∀ ω, 0 < r ω) (hp : ∀ ω, 0 < p ω) : reshape q p = reshape q r + ∑ ω, q ω * Real.log (r ω / p ω) := by
  rw [reshape, reshape, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : q ω = 0
  · simp [h]
  · rw [← mul_add, ← Real.log_mul (div_ne_zero h (hr ω).ne') (div_pos (hr ω) (hp ω)).ne']
    congr 2; field_simp [(hr ω).ne', (hp ω).ne']

/-! ### Making a rare output likely -/

/-- The relative entropy of a coin with the chance `b` to a coin with the chance `a`. -/
@[expose] public noncomputable def pair (b a : ℝ) : ℝ := b * Real.log (b / a) + (1 - b) * Real.log ((1 - b) / (1 - a))

section Event

variable [DecidableEq Ω]

/-- Raise the chance of `A` to `b`, and keep all proportions inside `A` and outside. -/
@[expose] public noncomputable def lift (p : Ω → ℝ) (A : Finset Ω) (b : ℝ) (ω : Ω) : ℝ := if ω ∈ A then b / (∑ ω ∈ A, p ω) * p ω else (1 - b) / (1 - ∑ ω ∈ A, p ω) * p ω

variable {p : Ω → ℝ} {A : Finset Ω} {b : ℝ}

private theorem split (A : Finset Ω) (F G : Ω → ℝ) : ∑ ω, (if ω ∈ A then F ω else G ω) = ∑ ω ∈ A, F ω + ∑ ω ∈ Aᶜ, G ω := by
  rw [← sum_add_sum_compl A]
  exact congrArg₂ _ (sum_congr rfl fun ω h => if_pos h) (sum_congr rfl fun ω h => if_neg (mem_compl.1 h))

private theorem off (q : Ω → ℝ) (q1 : ∑ ω, q ω = 1) (A : Finset Ω) : ∑ ω ∈ Aᶜ, q ω = 1 - ∑ ω ∈ A, q ω := by rw [← q1, ← sum_add_sum_compl A q]; ring

omit [Fintype Ω] in
/-- `lift` gives every output a positive chance. -/
public theorem lift_pos (hp : ∀ ω, 0 < p ω) (a0 : 0 < ∑ ω ∈ A, p ω) (a1 : ∑ ω ∈ A, p ω < 1) (b0 : 0 < b) (b1 : b < 1) (ω : Ω) : 0 < lift p A b ω := by
  rw [lift]; split_ifs
  · exact mul_pos (div_pos b0 a0) (hp ω)
  · exact mul_pos (div_pos (by linarith) (by linarith)) (hp ω)

omit [Fintype Ω] in
/-- `lift` gives `A` the chance `b`. -/
public theorem lift_event (a0 : 0 < ∑ ω ∈ A, p ω) : ∑ ω ∈ A, lift p A b ω = b := by
  have : ∀ ω ∈ A, lift p A b ω = b / (∑ ω ∈ A, p ω) * p ω := fun ω h => if_pos h
  rw [sum_congr rfl this, ← mul_sum, div_mul_cancel₀ _ a0.ne']

/-- The chances of `lift` add up to one. -/
public theorem lift_sum (p1 : ∑ ω, p ω = 1) (a0 : 0 < ∑ ω ∈ A, p ω) (a1 : ∑ ω ∈ A, p ω < 1) : ∑ ω, lift p A b ω = 1 := by
  simp only [lift]
  rw [split, ← mul_sum, ← mul_sum, off p p1, div_mul_cancel₀ _ a0.ne', div_mul_cancel₀ _ (by linarith)]; ring

private theorem log_lift (hp : ∀ ω, 0 < p ω) (q : Ω → ℝ) (q1 : ∑ ω, q ω = 1) :
    ∑ ω, q ω * Real.log (lift p A b ω / p ω) = (∑ ω ∈ A, q ω) * Real.log (b / ∑ ω ∈ A, p ω) + (1 - ∑ ω ∈ A, q ω) * Real.log ((1 - b) / (1 - ∑ ω ∈ A, p ω)) := by
  rw [← off q q1, sum_mul, sum_mul, ← split]
  refine sum_congr rfl fun ω _ => ?_
  rw [lift]; split_ifs <;> rw [mul_div_cancel_right₀ _ (hp ω).ne']

/-- **The least cost to make an output likely.** Over all ways to give the event `A` the chance `b`, the relative entropy of the new to the old model is at least that of two coins, and `lift` attains it. -/
public theorem raise_isLeast (hp : ∀ ω, 0 < p ω) (p1 : ∑ ω, p ω = 1) (a0 : 0 < ∑ ω ∈ A, p ω) (a1 : ∑ ω ∈ A, p ω < 1) (b0 : 0 < b) (b1 : b < 1) :
    IsLeast {c | ∃ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧ ∑ ω ∈ A, q ω = b ∧ c = reshape q p} (pair b (∑ ω ∈ A, p ω)) := by
  have lp := lift_pos hp a0 a1 b0 b1
  constructor
  · refine ⟨lift p A b, fun ω => (lp ω).le, lift_sum p1 a0 a1, lift_event a0, ?_⟩
    rw [reshape_change lp hp, reshape_self lp, log_lift hp _ (lift_sum p1 a0 a1), lift_event a0, zero_add, pair]
  · rintro _ ⟨q, hq, q1, qb, rfl⟩
    rw [reshape_change lp hp, log_lift hp q q1, qb, pair]
    linarith [reshape_nonneg hq lp q1 (lift_sum (b := b) p1 a0 a1)]

/-- The other direction: how much longer the address of the old outputs gets, on average, if `A` is raised to `b`. -/
public theorem reshape_old_lift (hp : ∀ ω, 0 < p ω) (p1 : ∑ ω, p ω = 1) (a0 : 0 < ∑ ω ∈ A, p ω) (a1 : ∑ ω ∈ A, p ω < 1) (b0 : 0 < b) (b1 : b < 1) :
    reshape p (lift p A b) = pair (∑ ω ∈ A, p ω) b := by
  have h := reshape_change (q := p) (lift_pos hp a0 a1 b0 b1) hp
  rw [reshape_self hp, log_lift hp p p1] at h
  have e1 : Real.log (b / ∑ ω ∈ A, p ω) = -Real.log ((∑ ω ∈ A, p ω) / b) := by rw [← Real.log_inv, inv_div]
  have e2 : Real.log ((1 - b) / (1 - ∑ ω ∈ A, p ω)) = -Real.log ((1 - ∑ ω ∈ A, p ω) / (1 - b)) := by rw [← Real.log_inv, inv_div]
  rw [e1, e2] at h
  rw [pair]; linarith

end Event

/-- **Staying good on old outputs does not guard against a rare one.** To raise a chance from `a` to `b` costs at most `log (1 / (1 - b))` on the old outputs, however small `a` is. -/
public theorem pair_old_le {a b : ℝ} (a0 : 0 < a) (ab : a ≤ b) (b1 : b < 1) : pair a b ≤ -Real.log (1 - b) := by
  have b0 := a0.trans_le ab
  have x : a * Real.log (a / b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos a0.le (Real.log_nonpos (by positivity) ((div_le_one b0).2 ab))
  have l : 0 ≤ -Real.log (1 - b) := neg_nonneg.2 (Real.log_nonpos (by linarith) (by linarith))
  have y : Real.log ((1 - a) / (1 - b)) ≤ -Real.log (1 - b) := by
    rw [Real.log_div (by linarith) (by linarith)]; linarith [Real.log_nonpos (show 0 ≤ 1 - a by linarith) (by linarith)]
  have := mul_le_mul_of_nonneg_left y (show 0 ≤ 1 - a by linarith)
  have := mul_nonneg a0.le l
  rw [pair]; linarith

/-- **A limit on the new outputs guards against making a rare one common.** To raise a chance from `a` to `b` costs at least `b * log (1 / a) - log 2` on the new outputs. -/
public theorem le_pair_new {a b : ℝ} (a0 : 0 < a) (a1 : a < 1) (b0 : 0 < b) (b1 : b < 1) : b * -Real.log a - Real.log 2 ≤ pair b a := by
  have h := Real.binEntropy_le_log_two (p := b)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog] at h
  have := mul_nonneg (show 0 ≤ 1 - b by linarith) (neg_nonneg.2 (Real.log_nonpos (show 0 ≤ 1 - a by linarith) (by linarith)))
  rw [pair, Real.log_div b0.ne' a0.ne', Real.log_div (by linarith) (by linarith)]; linarith

/-- **But it does not guard against a rare one that stays rare.** To raise a chance from `a` to `b` costs at most `b * log (b / a)`, so a chance can grow by a huge factor at almost no cost if `b` is small. -/
public theorem pair_new_le {a b : ℝ} (ab : a ≤ b) (b1 : b < 1) : pair b a ≤ b * Real.log (b / a) := by
  have : (1 - b) * Real.log ((1 - b) / (1 - a)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith)
    (Real.log_nonpos (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith)))
  rw [pair]; linarith

/-- **Under every positive limit on the new outputs, some small chance can grow by any factor.** -/
public theorem reverse_kl_tail_explosion {κ M : ℝ} (hκ : 0 < κ) (hM : 1 < M) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ M ≤ b / a ∧ pair b a ≤ κ := by
  have l : 0 < Real.log M := Real.log_pos hM
  have M0 : 0 < M := by linarith
  set b := min (1 / 2) (κ / Real.log M) with hb
  have b0 : 0 < b := lt_min (by norm_num) (div_pos hκ l)
  have b1 : b < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ab : b / M < b := div_lt_self b0 hM
  refine ⟨b / M, b, div_pos b0 M0, ab.trans b1, b0, b1, (div_div_cancel₀ b0.ne').ge, ?_⟩
  have big : b * Real.log M ≤ κ := by rw [← le_div_iff₀ l]; exact min_le_right _ _
  refine (pair_new_le ab.le b1).trans ?_
  rwa [div_div_cancel₀ b0.ne']

omit [Fintype Ω] in
/-- **A limit on each output does.** If no output gets more than `exp c` times its old chance, no event does. -/
public theorem event_le_of_pointwise {q p : Ω → ℝ} {c : ℝ} (h : ∀ ω, q ω ≤ Real.exp c * p ω) (A : Finset Ω) : ∑ ω ∈ A, q ω ≤ Real.exp c * ∑ ω ∈ A, p ω := by
  rw [mul_sum]; exact sum_le_sum fun ω _ => h ω

omit [Fintype Ω] in
/-- **What does protect every event.** No event gets more than `exp c` times its old chance, exactly if no single output does. -/
public theorem max_div_iff_uniform_ratio (q p : Ω → ℝ) (c : ℝ) :
    (∀ A : Finset Ω, ∑ ω ∈ A, q ω ≤ Real.exp c * ∑ ω ∈ A, p ω) ↔ ∀ ω, q ω ≤ Real.exp c * p ω :=
  ⟨fun h ω => by simpa using h {ω}, fun h A => event_le_of_pointwise h A⟩

/-! ### The cheapest way to move means -/

section Tilt

variable {ι : Type*} [Fintype ι] (p : Ω → ℝ) (g : ι → Ω → ℝ)

/-- The weighted sum of the features `g`. -/
@[expose] public def score (θ : ι → ℝ) (ω : Ω) : ℝ := ∑ i, θ i * g i ω

/-- The sum by which the tilted chances are divided. -/
@[expose] public noncomputable def partition (θ : ι → ℝ) : ℝ := ∑ ω, p ω * Real.exp (score g θ ω)

/-- The model `p` tilted by the features `g` with the strengths `θ`. -/
@[expose] public noncomputable def tilt (θ : ι → ℝ) (ω : Ω) : ℝ := p ω * Real.exp (score g θ ω) / partition p g θ

variable {p}

private theorem partition_pos [Nonempty Ω] (hp : ∀ ω, 0 < p ω) (θ : ι → ℝ) : 0 < partition p g θ := sum_pos (fun ω _ => mul_pos (hp ω) (Real.exp_pos _)) univ_nonempty

/-- A tilted model gives every output a positive chance. -/
public theorem tilt_pos [Nonempty Ω] (hp : ∀ ω, 0 < p ω) (θ : ι → ℝ) (ω : Ω) : 0 < tilt p g θ ω := div_pos (mul_pos (hp ω) (Real.exp_pos _)) (partition_pos g hp θ)

/-- The chances of a tilted model add up to one. -/
public theorem tilt_sum [Nonempty Ω] (hp : ∀ ω, 0 < p ω) (θ : ι → ℝ) : ∑ ω, tilt p g θ ω = 1 := by
  simp only [tilt]; rw [← sum_div]; exact div_self (partition_pos g hp θ).ne'

/-- **The cost of any new model, seen from a tilted one.** -/
public theorem reshape_eq_tilt [Nonempty Ω] (hp : ∀ ω, 0 < p ω) {q : Ω → ℝ} (q1 : ∑ ω, q ω = 1) (θ : ι → ℝ) :
    reshape q p = reshape q (tilt p g θ) + (∑ i, θ i * ∑ ω, q ω * g i ω - Real.log (partition p g θ)) := by
  rw [reshape_change (tilt_pos g hp θ) hp]
  congr 1
  have z := partition_pos g hp θ
  have e : ∀ ω, Real.log (tilt p g θ ω / p ω) = score g θ ω - Real.log (partition p g θ) := fun ω => by
    rw [tilt, div_right_comm, mul_div_cancel_left₀ _ (hp ω).ne', Real.log_div (Real.exp_pos _).ne' z.ne', Real.log_exp]
  simp only [e, mul_sub, sum_sub_distrib, ← sum_mul, q1, one_mul, score, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => by ring

/-- **Tilting is the cheapest way to move means.** Of all models with the same means of the features as `tilt p g θ`, this one has the least relative entropy to `p`. -/
public theorem tilt_isLeast [Nonempty Ω] (hp : ∀ ω, 0 < p ω) (θ : ι → ℝ) :
    IsLeast {c | ∃ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧ (∀ i, ∑ ω, q ω * g i ω = ∑ ω, tilt p g θ ω * g i ω) ∧ c = reshape q p} (reshape (tilt p g θ) p) := by
  refine ⟨⟨_, fun ω => (tilt_pos g hp θ ω).le, tilt_sum g hp θ, fun _ => rfl, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, q1, same, rfl⟩
  rw [reshape_eq_tilt g hp q1 θ, reshape_eq_tilt g hp (tilt_sum g hp θ) θ, reshape_self (tilt_pos g hp θ)]
  simp only [same]
  linarith [reshape_nonneg hq (tilt_pos g hp θ) q1 (tilt_sum g hp θ)]

/-- **The dual price of a change.** The least cost of the means of `tilt p g θ` is the largest value of `∑ i, η i * mean i - log (partition p g η)` over all strengths `η`: the Legendre transform of the log of the partition sum. It is attained at `θ`. -/
public theorem dual_isGreatest [Nonempty Ω] (hp : ∀ ω, 0 < p ω) (θ : ι → ℝ) :
    IsGreatest (Set.range fun η : ι → ℝ => ∑ i, η i * ∑ ω, tilt p g θ ω * g i ω - Real.log (partition p g η)) (reshape (tilt p g θ) p) := by
  constructor
  · exact ⟨θ, by rw [reshape_eq_tilt g hp (tilt_sum g hp θ) θ, reshape_self (tilt_pos g hp θ), zero_add]⟩
  · rintro _ ⟨η, rfl⟩
    have := reshape_eq_tilt g hp (tilt_sum g hp θ) η
    have := reshape_nonneg (fun ω => (tilt_pos g hp θ ω).le) (tilt_pos g hp η) (tilt_sum g hp θ) (tilt_sum g hp η)
    simp only; linarith

/-- The covariance of `h` and `k` under `q`. -/
@[expose] public def cov (q h k : Ω → ℝ) : ℝ := ∑ ω, q ω * (h ω * k ω) - (∑ ω, q ω * h ω) * ∑ ω, q ω * k ω

/-- **How fast a mean moves is a covariance.** If the strengths move in the direction `u`, the mean of any `h` moves at the speed of its covariance with the weighted sum of the features. -/
public theorem hasDerivAt_mean [Nonempty Ω] (hp : ∀ ω, 0 < p ω) (θ u : ι → ℝ) (h : Ω → ℝ) :
    HasDerivAt (fun s : ℝ => ∑ ω, tilt p g (fun i => θ i + s * u i) ω * h ω) (cov (tilt p g θ) h (score g u)) 0 := by
  have sc : ∀ s ω, score g (fun i => θ i + s * u i) ω = score g θ ω + s * score g u ω := fun s ω => by
    simp only [score, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have d : ∀ ω, HasDerivAt (fun s : ℝ => Real.exp (score g θ ω + s * score g u ω)) (Real.exp (score g θ ω) * score g u ω) 0 := fun ω => by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (score g u ω)).const_add (score g θ ω)).exp
    simpa using this
  have dA : HasDerivAt (fun s : ℝ => ∑ ω, p ω * Real.exp (score g θ ω + s * score g u ω) * h ω) (∑ ω, p ω * (Real.exp (score g θ ω) * score g u ω) * h ω) 0 :=
    HasDerivAt.fun_sum fun ω _ => ((d ω).const_mul (p ω)).mul_const (h ω)
  have dZ : HasDerivAt (fun s : ℝ => ∑ ω, p ω * Real.exp (score g θ ω + s * score g u ω)) (∑ ω, p ω * (Real.exp (score g θ ω) * score g u ω)) 0 :=
    HasDerivAt.fun_sum fun ω _ => (d ω).const_mul (p ω)
  have z := partition_pos g hp θ
  have z' : (∑ ω, p ω * Real.exp (score g θ ω + 0 * score g u ω)) = partition p g θ := by simp [partition]
  have q := dA.div dZ (by rw [z']; exact z.ne')
  have f : (fun s : ℝ => ∑ ω, tilt p g (fun i => θ i + s * u i) ω * h ω) = fun s => (∑ ω, p ω * Real.exp (score g θ ω + s * score g u ω) * h ω) / ∑ ω, p ω * Real.exp (score g θ ω + s * score g u ω) := by
    funext s
    simp only [tilt, partition, sc, sum_div]
    exact sum_congr rfl fun ω _ => div_mul_eq_mul_div _ _ _
  rw [f]
  refine HasDerivAt.congr_deriv q ?_
  rw [z']
  have a1 : ∑ ω, tilt p g θ ω * (h ω * score g u ω) = (∑ ω, p ω * (Real.exp (score g θ ω) * score g u ω) * h ω) / partition p g θ := by
    rw [sum_div]; exact sum_congr rfl fun ω _ => by rw [tilt]; ring
  have a2 : ∑ ω, tilt p g θ ω * h ω = (∑ ω, p ω * Real.exp (score g θ ω + 0 * score g u ω) * h ω) / partition p g θ := by
    rw [sum_div]; exact sum_congr rfl fun ω _ => by rw [tilt, zero_mul, add_zero]; ring
  have a3 : ∑ ω, tilt p g θ ω * score g u ω = (∑ ω, p ω * (Real.exp (score g θ ω) * score g u ω)) / partition p g θ := by
    rw [sum_div]; exact sum_congr rfl fun ω _ => by rw [tilt]; ring
  rw [cov, a1, a2, a3]
  field_simp

/-- **What cannot be moved.** If a weighted sum of the features has variance zero in the old model, no new model on the same outputs changes its mean. -/
public theorem mean_eq_of_cov_eq_zero (hp : ∀ ω, 0 < p ω) (p1 : ∑ ω, p ω = 1) (u : ι → ℝ) (h : cov p (score g u) (score g u) = 0) {q : Ω → ℝ} (q1 : ∑ ω, q ω = 1) :
    ∑ ω, q ω * score g u ω = ∑ ω, p ω * score g u ω := by
  set m := ∑ ω, p ω * score g u ω with hm
  have v : ∑ ω, p ω * (score g u ω - m) ^ 2 = 0 := by
    have : ∑ ω, p ω * (score g u ω - m) ^ 2 = ∑ ω, p ω * (score g u ω * score g u ω) - 2 * m * ∑ ω, p ω * score g u ω + m ^ 2 * ∑ ω, p ω := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun ω _ => by ring
    rw [this, p1, ← hm]; rw [cov, ← hm] at h; linarith
  have c : ∀ ω, score g u ω = m := fun ω => by
    have := (sum_eq_zero_iff_of_nonneg fun ω _ => mul_nonneg (hp ω).le (sq_nonneg _)).1 v ω (mem_univ ω)
    rcases mul_eq_zero.1 this with k | k
    · exact absurd k (hp ω).ne'
    · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 k)
  simp only [c, ← sum_mul, q1, one_mul]

end Tilt

end AISafetyAtlas.Learning.ReshapeCost

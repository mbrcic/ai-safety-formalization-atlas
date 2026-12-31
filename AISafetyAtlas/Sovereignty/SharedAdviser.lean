module

public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Tactic

/-!
# How many voters may rely on the same AI model before a large vote stops being wise?

`n` people judge a yes/no question alone, each right with the chance `p > 1/2`. `D` more people vote as their AI model says. Condorcet's theorem says that a large majority of independent
voters is almost surely right. When does that survive?

* `few_followers`, `share` -- **the limit is the share `(2 p - 1) / (2 p)` of all voters.** Below it the people who judge alone carry the vote, even if every model is wrong, and the chance of
  a wrong majority falls exponentially with `n`.
* `one_model` -- **above it, with one shared model, the majority of a large vote is right as often as the model, and no more.** The difference is at most `slip`, which is small for many voters
  and near 1 close to the limit. More voters do not help.
* `all_models_wrong` -- **no fixed number of models repairs this.** If the followers of all models together are above the limit, the majority is wrong at least with (nearly) the chance
  `∏ (1 - q j)` that all models are wrong at once.
* `majority` -- what helps is that no model is large: the chance of a wrong majority is at most `exp (-2 g² / (n + ∑ d j²))` for `d j` followers of model `j` and the margin
  `g = n (p - 1/2) + ∑ d j (q j - 1/2)`.

People who are right in 60% of the cases lose the wisdom of the crowd if more than 1 in 6 follows one model, also when the model is better than they are. In a small group the model helps; in a
large one it takes away what the group could have known. A rule for the number of models is not enough, since one of them can have most of the followers. A useful rule limits the share of the
largest model, keeps enough people who judge first and ask later, or counts all followers of one model as one vote, which is `majority` with `d j = 1`.

## Scope

* **The people who judge alone are independent of each other and of the models, and the models of each other.** Both are strong assumptions. Models that share data and methods fail together,
  and then many models count as few.
* Followers copy their model without a look. The question has two answers, a tie counts as wrong, and all votes count the same.
* The limit is about large numbers of voters. `slip` is the size of the error for a given number. Near the limit it is close to 1, and the theorems say little.

## Provenance

**The limit share is known.** P. Boland, F. Proschan and Y. Tong, *Modelling dependence in simple and indirect majority systems* (Journal of Applied Probability 26, 1989), have
an opinion leader in the place of the AI model, and show that more influence makes the majority worse if the leader is no better than the voters. K. Spiekermann and R. Goodin, *Courts of many minds* (British Journal of Political
Science 42, 2012, p. 567), give the limit: if voters follow the leader with a chance above `(p - 1/2) / p`, a large majority is right as often as the leader. They study several leaders
mostly by simulation. J. Karge and others, *To lead or to be led* (AAMAS 2024), have the limit for more than two answers and voters of unequal ability, and below it also a bound for a given
number of voters, from Hoeffding's inequality as here (Theorem 3). What is added here are the bound above the limit, bounds for several models with followers of different numbers, and the
proofs in Lean (search record NC-021 in `docs/provenance/formalization-search.json`). Hoeffding's lemma is from Mathlib.
-/


namespace AISafetyAtlas.Sovereignty.SharedAdviser

open Finset

variable {V H J : Type} [Fintype V] [Fintype H] [Fintype J]

/-- The chance of a pattern `x` of right (`true`) and wrong judgments, if judge `k` is right with the chance `r k`, independently of the others. -/
@[expose] public noncomputable def law (r : V → ℝ) (x : V → Bool) : ℝ := ∏ k, if x k then r k else 1 - r k

open scoped Classical in
@[expose] public noncomputable def chance (r : V → ℝ) (E : (V → Bool) → Prop) : ℝ := ∑ x, if E x then law r x else 0

/-- The votes for the right answer, if judge `k` carries `d k` votes. -/
@[expose] public def votes (d : V → ℕ) (x : V → Bool) : ℕ := ∑ k, if x k then d k else 0

/-- The right answer has more than half of all votes. -/
@[expose] public def Right (d : V → ℕ) (x : V → Bool) : Prop := ∑ k, d k < 2 * votes d x

private theorem law_nonneg {r : V → ℝ} (h : ∀ k, 0 ≤ r k ∧ r k ≤ 1) (x : V → Bool) : 0 ≤ law r x :=
  prod_nonneg fun k _ => by split_ifs; exacts [(h k).1, sub_nonneg.2 (h k).2]

open scoped Classical in
private theorem prod_law (r : V → ℝ) (f : V → Bool → ℝ) : ∑ x, law r x * ∏ k, f k (x k) = ∏ k, (r k * f k true + (1 - r k) * f k false) := by
  have e : ∀ x : V → Bool, law r x * ∏ k, f k (x k) = ∏ k, (if x k then r k else 1 - r k) * f k (x k) := fun x => by rw [law, prod_mul_distrib]
  have g : ∏ k, ∑ b : Bool, (if b then r k else 1 - r k) * f k b = ∑ x : V → Bool, ∏ k, (if x k then r k else 1 - r k) * f k (x k) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_congr rfl fun x _ => e x, ← g]
  exact prod_congr rfl fun k _ => by rw [Fintype.sum_bool]; simp

open scoped Classical in
private theorem total (r : V → ℝ) : ∑ x, law r x = 1 := by
  have := prod_law r fun _ _ => 1
  simpa using this

private theorem chance_mono {r : V → ℝ} (h : ∀ k, 0 ≤ r k ∧ r k ≤ 1) {E F : (V → Bool) → Prop} (i : ∀ x, E x → F x) : chance r E ≤ chance r F :=
  sum_le_sum fun x _ => by
    by_cases hE : E x
    · rw [if_pos hE, if_pos (i x hE)]
    · rw [if_neg hE]; split_ifs; exacts [law_nonneg h x, le_rfl]

private theorem chance_not (r : V → ℝ) (E : (V → Bool) → Prop) : chance r (fun x => ¬ E x) = 1 - chance r E := by
  classical
  rw [← total r, chance, chance, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by by_cases h : E x <;> simp [h]

/-- Hoeffding's lemma for one vote. -/
private theorem one_vote {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (s : ℝ) : r * Real.exp (-(s * (1 - r))) + (1 - r) * Real.exp (s * r) ≤ Real.exp (s ^ 2 / 8) := by
  open MeasureTheory ProbabilityTheory in
  let ν : Measure Bool := ENNReal.ofReal r • Measure.dirac true + ENNReal.ofReal (1 - r) • Measure.dirac false
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add r0 (sub_nonneg.2 r1)]; simp⟩
  have f1 : IsFiniteMeasure (ENNReal.ofReal r • (Measure.dirac true : Measure Bool)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have f2 : IsFiniteMeasure (ENNReal.ofReal (1 - r) • (Measure.dirac false : Measure Bool)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have I : ∀ f : Bool → ℝ, ∫ b, f b ∂ν = r * f true + (1 - r) * f false := fun f => by
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal r0, ENNReal.toReal_ofReal (sub_nonneg.2 r1)]
    rfl
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := fun b => if b then (1 : ℝ) else 0) (a := 0) (b := 1) Measurable.of_discrete.aemeasurable
    (Filter.Eventually.of_forall fun b => by cases b <;> simp)).mgf_le (-s)
  rw [mgf, I, I] at h
  simp only [if_true, Bool.false_eq_true, if_false, mul_one, mul_zero, add_zero, sub_zero, nnnorm_one] at h
  have e : Real.exp (s ^ 2 / 8) = Real.exp ((((1 : NNReal) / 2) ^ 2 : NNReal) * (-s) ^ 2 / 2) := by congr 1; push_cast; ring
  rw [e]
  refine le_trans (le_of_eq ?_) h
  congr 3 <;> ring

open scoped Classical in
/-- **Hoeffding's inequality** for votes with weights. A weight may also be negative. -/
private theorem tail {r : V → ℝ} (h : ∀ k, 0 ≤ r k ∧ r k ≤ 1) (a : V → ℝ) {u : ℝ} :
    chance r (fun x => ∑ k, a k * ((if x k then 1 else 0) - r k) ≤ -u) ≤ Real.exp (-(2 * u ^ 2) / ∑ k, a k ^ 2) ∨ u < 0 := by
  rcases lt_or_ge u 0 with u0 | u0
  · exact Or.inr u0
  left
  set A := ∑ k, a k ^ 2 with hA
  have A0 : 0 ≤ A := sum_nonneg fun k _ => sq_nonneg _
  set l := 4 * u / A with hl
  have l0 : 0 ≤ l := by positivity
  have step : ∀ x, (if ∑ k, a k * ((if x k then 1 else 0) - r k) ≤ -u then law r x else 0) ≤
      Real.exp (-(l * u)) * (law r x * ∏ k, Real.exp (-(l * a k * ((if x k then 1 else 0) - r k)))) := fun x => by
    have e : Real.exp (-(l * u)) * (law r x * ∏ k, Real.exp (-(l * a k * ((if x k then 1 else 0) - r k)))) =
        law r x * Real.exp (-(l * (u + ∑ k, a k * ((if x k then 1 else 0) - r k)))) := by
      have s : -(l * (u + ∑ k, a k * ((if x k then (1 : ℝ) else 0) - r k))) = -(l * u) + ∑ k, -(l * a k * ((if x k then 1 else 0) - r k)) := by
        rw [sum_neg_distrib, mul_add, mul_sum, neg_add]; congr 2; exact sum_congr rfl fun k _ => by ring
      rw [s, Real.exp_add, Real.exp_sum]; ring
    rw [e]
    split_ifs with c
    · exact le_mul_of_one_le_right (law_nonneg h x) (Real.one_le_exp (by nlinarith))
    · exact mul_nonneg (law_nonneg h x) (Real.exp_pos _).le
  calc chance r _ ≤ ∑ x, Real.exp (-(l * u)) * (law r x * ∏ k, Real.exp (-(l * a k * ((if x k then 1 else 0) - r k)))) := by
        unfold chance; exact sum_le_sum fun x _ => by convert step x
    _ = Real.exp (-(l * u)) * ∏ k, (r k * Real.exp (-(l * a k * (1 - r k))) + (1 - r k) * Real.exp (l * a k * r k)) := by
        rw [← mul_sum, prod_law r fun k b => Real.exp (-(l * a k * ((if b then 1 else 0) - r k)))]
        congr 1; refine prod_congr rfl fun k _ => ?_
        simp
    _ ≤ Real.exp (-(l * u)) * ∏ k, Real.exp ((l * a k) ^ 2 / 8) := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod (fun k _ => add_nonneg (mul_nonneg (h k).1 (Real.exp_pos _).le) (mul_nonneg (sub_nonneg.2 (h k).2) (Real.exp_pos _).le)) fun k _ => one_vote (h k).1 (h k).2 _) (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_sum, ← Real.exp_add]
        congr 1
        have : ∑ k, (l * a k) ^ 2 / 8 = l ^ 2 * A / 8 := by rw [hA, mul_sum, sum_div]; exact sum_congr rfl fun k _ => by ring
        rw [this]
        rcases A0.eq_or_lt with z | z
        · rw [hl, ← z]; simp
        · rw [hl]; field_simp; ring

private theorem votes_cast (d : V → ℕ) (x : V → Bool) : (votes d x : ℝ) = ∑ k, (d k : ℝ) * if x k then 1 else 0 := by
  rw [votes]; push_cast; exact sum_congr rfl fun k _ => by split_ifs <;> simp

private theorem concentration {r : V → ℝ} (h : ∀ k, 0 ≤ r k ∧ r k ≤ 1) (d : V → ℕ) (margin : 0 ≤ ∑ k, (d k : ℝ) * (r k - 1 / 2)) :
    chance r (fun x => ¬ Right d x) ≤ Real.exp (-(2 * (∑ k, (d k : ℝ) * (r k - 1 / 2)) ^ 2) / ∑ k, (d k : ℝ) ^ 2) := by
  refine le_trans (chance_mono h fun x hx => ?_) ((tail h (fun k => (d k : ℝ))).resolve_right (not_lt.2 margin))
  have w : (2 : ℝ) * votes d x ≤ ∑ k, (d k : ℝ) := by exact_mod_cast not_lt.1 hx
  rw [votes_cast] at w
  have e : ∑ k, (d k : ℝ) * ((if x k then 1 else 0) - r k) = ∑ k, (d k : ℝ) * (if x k then 1 else 0) - ∑ k, (d k : ℝ) * (r k - 1 / 2) - (∑ k, (d k : ℝ)) / 2 := by
    rw [sum_div, ← sum_sub_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [e]; linarith

/-- The chances and the followers if the people `H` judge alone and the models `J` have followers. -/
@[expose] public def rates (p : ℝ) (q : J → ℝ) : H ⊕ J → ℝ := Sum.elim (fun _ => p) q

@[expose] public def weights (f : J → ℕ) : H ⊕ J → ℕ := Sum.elim (fun _ => 1) f

/-- **Many small models are fine.** The chance that the majority is wrong falls with the margin, and grows with the sum of the squares of the numbers of followers. -/
public theorem majority {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {q : J → ℝ} (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (f : J → ℕ) (margin : 0 ≤ Fintype.card H * (p - 1 / 2) + ∑ j, (f j : ℝ) * (q j - 1 / 2)) :
    chance (rates (H := H) p q) (fun x => ¬ Right (weights f) x) ≤
      Real.exp (-(2 * (Fintype.card H * (p - 1 / 2) + ∑ j, (f j : ℝ) * (q j - 1 / 2)) ^ 2) / (Fintype.card H + ∑ j, (f j : ℝ) ^ 2)) := by
  have e1 : ∑ k, ((weights (H := H) f k : ℕ) : ℝ) * (rates p q k - 1 / 2) = Fintype.card H * (p - 1 / 2) + ∑ j, (f j : ℝ) * (q j - 1 / 2) := by
    simp only [Fintype.sum_sum_type, weights, rates, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, nsmul_eq_mul, Nat.cast_one, one_mul]
  have e2 : ∑ k, ((weights (H := H) f k : ℕ) : ℝ) ^ 2 = Fintype.card H + ∑ j, (f j : ℝ) ^ 2 := by simp [Fintype.sum_sum_type, weights]
  have := concentration (r := rates (H := H) p q) (by rintro (i | j); exacts [hp, hq j]) (weights f) (by rw [e1]; exact margin)
  rwa [e1, e2] at this

/-- What the people who judge alone can still turn round. -/
@[expose] public noncomputable def slip (n D : ℕ) (p : ℝ) : ℝ := Real.exp (-(2 * (n * (1 / 2 - p) + D / 2) ^ 2) / n)

private theorem alone_high {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {D : ℕ} (many : Fintype.card H * (2 * p - 1) ≤ D) :
    chance (fun _ : H => p) (fun x => Fintype.card H + D < 2 * votes (fun _ => 1) x) ≤ slip (Fintype.card H) D p := by
  have t := (tail (V := H) (r := fun _ => p) (fun _ => hp) (fun _ => -1) (u := Fintype.card H * (1 / 2 - p) + D / 2)).resolve_right (by linarith)
  have c : ∑ _k : H, (-1 : ℝ) ^ 2 = Fintype.card H := by simp
  rw [c] at t
  refine le_trans (chance_mono (fun _ => hp) fun x hx => ?_) t
  have w : (Fintype.card H : ℝ) + D < 2 * (votes (fun _ => 1) x : ℕ) := by exact_mod_cast hx
  have e : ∑ k : H, (-1 : ℝ) * ((if x k then 1 else 0) - p) = -((votes (fun _ => 1) x : ℕ) : ℝ) + Fintype.card H * p := by
    have n : (Fintype.card H : ℝ) * p = ∑ _k : H, p := by simp
    rw [votes_cast, ← sum_neg_distrib, n, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by push_cast; ring
  rw [e]; linarith

private theorem alone_low {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {c : ℝ} {u : ℝ} (u0 : 0 ≤ u) (hc : c ≤ Fintype.card H * p - u) :
    chance (fun _ : H => p) (fun x => (votes (fun _ => 1) x : ℝ) ≤ c) ≤ Real.exp (-(2 * u ^ 2) / Fintype.card H) := by
  have t := (tail (V := H) (r := fun _ => p) (fun _ => hp) (fun _ => 1) (u := u)).resolve_right (not_lt.2 u0)
  have c' : ∑ _k : H, (1 : ℝ) ^ 2 = Fintype.card H := by simp
  rw [c'] at t
  refine le_trans (chance_mono (fun _ => hp) fun x hx => ?_) t
  rw [votes_cast] at hx
  have e : ∑ k : H, (1 : ℝ) * ((if x k then 1 else 0) - p) = (∑ k : H, ((1 : ℕ) : ℝ) * if x k then 1 else 0) - Fintype.card H * p := by
    have : (Fintype.card H : ℝ) * p = ∑ _k : H, p := by simp
    rw [this, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by push_cast; ring
  rw [e]; linarith

/-- **Below the limit share the people who judge alone decide,** even if every model is wrong. -/
public theorem few_followers {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {D : ℕ} (few : (D : ℝ) ≤ Fintype.card H * (2 * p - 1)) :
    chance (fun _ : H => p) (fun x => ¬ Fintype.card H + D < 2 * votes (fun _ => 1) x) ≤ slip (Fintype.card H) D p := by
  have t := alone_low (H := H) hp (c := (Fintype.card H + D) / 2) (u := -(Fintype.card H * (1 / 2 - p) + D / 2)) (by linarith) (by linarith)
  rw [neg_sq] at t
  refine le_trans (chance_mono (fun _ => hp) fun x hx => ?_) t
  have : 2 * (votes (fun _ => 1) x : ℝ) ≤ Fintype.card H + D := by exact_mod_cast not_lt.1 hx
  linarith

/-- If all models say the same, right or wrong, the rest is up to the people who judge alone. -/
private theorem all_same (p : ℝ) (q : J → ℝ) (b : Bool) (E : (H → Bool) → Prop) :
    chance (rates p q) (fun x : H ⊕ J → Bool => (∀ j, x (Sum.inr j) = b) ∧ E fun i => x (Sum.inl i)) = (∏ j, if b then q j else 1 - q j) * chance (fun _ : H => p) E := by
  classical
  have key := ((Equiv.sumArrowEquivProdArrow H J Bool).symm.sum_comp
    fun x : H ⊕ J → Bool => if (∀ j, x (Sum.inr j) = b) ∧ E (fun i => x (Sum.inl i)) then law (rates p q) x else 0).symm
  refine Eq.trans (by unfold chance; congr!) (key.trans ?_)
  rw [Fintype.sum_prod_type, chance, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (fun _ => b)]
  · have l : law (rates p q) ((Equiv.sumArrowEquivProdArrow H J Bool).symm (y, fun _ => b)) = (∏ j, if b then q j else 1 - q j) * law (fun _ : H => p) y := by
      rw [law, Fintype.prod_sum_type, mul_comm]; rfl
    rw [l]
    by_cases h : E y
    · rw [if_pos h, if_pos ⟨fun _ => rfl, h⟩]
    · rw [if_neg h, if_neg fun k => h k.2, mul_zero]
  · intro z _ hz
    exact if_neg fun k => hz (funext fun j => k.1 j)
  · exact fun h => absurd (mem_univ _) h

private theorem votes_split (f : J → ℕ) (x : H ⊕ J → Bool) : votes (weights f) x = votes (fun _ : H => 1) (fun i => x (Sum.inl i)) + ∑ j, if x (Sum.inr j) then f j else 0 := by
  rw [votes, Fintype.sum_sum_type]; rfl

private theorem size (f : J → ℕ) : ∑ k, weights (H := H) f k = Fintype.card H + ∑ j, f j := by simp [Fintype.sum_sum_type, weights]

/-- **Above the limit share the majority is wrong whenever all models are wrong,** up to the small term `slip`. This holds for any number of models and any split of the followers. -/
public theorem all_models_wrong {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {q : J → ℝ} (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (f : J → ℕ) (many : Fintype.card H * (2 * p - 1) ≤ (∑ j, f j : ℕ)) :
    chance (rates (H := H) p q) (Right (weights f)) ≤ 1 - (∏ j, (1 - q j)) * (1 - slip (Fintype.card H) (∑ j, f j) p) := by
  have h : ∀ k, 0 ≤ rates (H := H) p q k ∧ rates (H := H) p q k ≤ 1 := by rintro (i | j); exacts [hp, hq j]
  have s := all_same (H := H) p q false fun y => ¬ Fintype.card H + ∑ j, f j < 2 * votes (fun _ => 1) y
  rw [chance_not] at s
  simp only [Bool.false_eq_true, if_false] at s
  have m := chance_mono h (E := fun x : H ⊕ J → Bool => (∀ j, x (Sum.inr j) = false) ∧ ¬ Fintype.card H + ∑ j, f j < 2 * votes (fun _ => 1) fun i => x (Sum.inl i)) (F := fun x => ¬ Right (weights f) x) fun x hx => by
    rw [Right, size, votes_split]
    simpa [hx.1] using hx.2
  rw [chance_not, s] at m
  have := mul_le_mul_of_nonneg_left (sub_le_sub_left (alone_high hp many) 1) (prod_nonneg fun j (_ : j ∈ (univ : Finset J)) => sub_nonneg.2 (hq j).2)
  linarith

/-- And it is right whenever all models are right. -/
private theorem all_right {p : ℝ} (hp : 1 / 2 ≤ p ∧ p ≤ 1) {q : J → ℝ} (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (f : J → ℕ) (many : Fintype.card H * (2 * p - 1) ≤ (∑ j, f j : ℕ)) :
    (∏ j, q j) * (1 - slip (Fintype.card H) (∑ j, f j) p) ≤ chance (rates (H := H) p q) (Right (weights f)) := by
  have hp' : 0 ≤ p ∧ p ≤ 1 := ⟨by linarith [hp.1], hp.2⟩
  have h : ∀ k, 0 ≤ rates (H := H) p q k ∧ rates (H := H) p q k ≤ 1 := by rintro (i | j); exacts [hp', hq j]
  have s := all_same (H := H) p q true fun y => ¬ (votes (fun _ => 1) y : ℝ) ≤ (Fintype.card H - (∑ j, f j : ℕ)) / 2
  rw [chance_not] at s
  simp only [if_true] at s
  have m := chance_mono h (E := fun x : H ⊕ J → Bool => (∀ j, x (Sum.inr j) = true) ∧ ¬ (votes (fun _ => 1) (fun i => x (Sum.inl i)) : ℝ) ≤ (Fintype.card H - (∑ j, f j : ℕ)) / 2) (F := Right (weights f)) fun x hx => by
    have w : (Fintype.card H : ℝ) - (∑ j, f j : ℕ) < 2 * votes (fun _ => 1) (fun i => x (Sum.inl i)) := by linarith [not_le.1 hx.2]
    have w' : Fintype.card H < 2 * votes (fun _ => 1) (fun i => x (Sum.inl i)) + ∑ j, f j := by
      have : (Fintype.card H : ℝ) < 2 * votes (fun _ => 1) (fun i => x (Sum.inl i)) + (∑ j, f j : ℕ) := by linarith
      exact_mod_cast this
    rw [Right, size, votes_split]
    simp only [hx.1, if_true]; omega
  rw [s] at m
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (prod_nonneg fun j _ => (hq j).1)) m
  have u0 : 0 ≤ Fintype.card H * (1 / 2 - p) + ((∑ j, f j : ℕ) : ℝ) / 2 := by linarith
  refine alone_low hp' u0 ?_
  have : 0 ≤ (Fintype.card H : ℝ) * (p - 1 / 2) := mul_nonneg (Nat.cast_nonneg _) (by linarith [hp.1])
  linarith

/-- **So with one model above the limit share, the majority is as good as the model alone,** however many people vote. -/
public theorem one_model {p q : ℝ} (hp : 1 / 2 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) {D : ℕ} (many : Fintype.card H * (2 * p - 1) ≤ D) :
    |chance (rates (H := H) p fun _ : Unit => q) (Right (weights fun _ => D)) - q| ≤ slip (Fintype.card H) D p := by
  have a := all_models_wrong (H := H) (J := Unit) ⟨by linarith [hp.1], hp.2⟩ (fun _ => hq) (fun _ => D) (by simpa using many)
  have b := all_right (H := H) (J := Unit) hp (fun _ => hq) (fun _ => D) (by simpa using many)
  simp only [univ_unique, prod_singleton, sum_singleton] at a b
  have s0 : 0 ≤ slip (Fintype.card H) D p := (Real.exp_pos _).le
  rw [abs_le]
  constructor <;> nlinarith [hq.1, hq.2, mul_nonneg hq.1 s0, mul_nonneg (sub_nonneg.2 hq.2) s0]

/-- The limit as a share of all voters: `(2 p - 1) / (2 p)`. -/
public theorem share {n D p : ℝ} : n * (2 * p - 1) < D ↔ (2 * p - 1) * (n + D) < 2 * p * D := by
  constructor <;> intro h <;> linarith

end AISafetyAtlas.Sovereignty.SharedAdviser

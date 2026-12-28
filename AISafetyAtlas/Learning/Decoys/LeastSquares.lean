module

public import AISafetyAtlas.Learning.Decoys.Greedy

/-!
# Greedy with least squares

The learner predicts the mean reward of each action, takes the hypothesis with the least sum of squared errors, and does
what is best under it. This is Greedy of Slivkins, Xu and Zuo (NeurIPS 2025, section 3), here with rewards in `[0, 1]`
and any noise; the paper has Gaussian noise.

* `regret_leastSquares_le` -- Theorem 1(a), **with a bound that does not grow with time**: if no wrong action has the
  same mean under a hypothesis that takes it for best, the regret is at most
  `T₀ + K * (2 / Γ ^ 2 * (ln |F| + 1) + 2)`.
* `lead_le_stuck_leastSquares` -- the other half, from the data: as long as the decoy fits better than all others
  together, the learner may stay with it for ever.

Only the means matter here. The learner need not know what the noise is like.

Not here: the lower bound of Theorem 1(b) after one sample of each action, which is about Gaussian noise, and contexts.
No AI-system bridge is asserted.
-/

namespace AISafetyAtlas.Learning.Decoys

open AISafetyAtlas.Decision AISafetyAtlas.Learning.LanguageFeedback
open AISafetyAtlas.Learning.LanguageFeedback.Problem
open scoped ENNReal

universe u v

variable {H : Type u} {A : Type v}

/-- **A bandit with least squares**: `f η a` is the distribution of the reward, and the loss is the squared error of the
mean. -/
@[expose] public noncomputable def leastSquares (f : H → A → PMF ℝ) : Problem H A ℝ :=
  ⟨f, fun η a => expect (f η a) id, fun a y η => (expect (f η a) id - y) ^ 2⟩

variable {f : H → A → PMF ℝ}

/-- All rewards are between `0` and `1`. -/
@[expose] public def UnitRewards (f : H → A → PMF ℝ) : Prop := ∀ η a, ∀ y ∈ (f η a).support, y ∈ Set.Icc (0 : ℝ) 1

/-- The average of a reward cut to `[0, 1]` is that of the reward. -/
private theorem expect_cut {p : PMF ℝ} (hp : ∀ y ∈ p.support, y ∈ Set.Icc (0 : ℝ) 1) :
    expect p id = expect p fun y => max 0 (min y 1) :=
  expect_congr_on_support p fun y hy => by
    rw [id, min_eq_left (hp y hy).2, max_eq_right (hp y hy).1]

private theorem cut_mem (y : ℝ) : 0 ≤ max 0 (min y 1) ∧ max 0 (min y 1) ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private theorem mean_mem {p : PMF ℝ} (hp : ∀ y ∈ p.support, y ∈ Set.Icc (0 : ℝ) 1) :
    expect p id ∈ Set.Icc (0 : ℝ) 1 := by
  rw [expect_cut hp]
  exact ⟨expect_nonneg _ fun y => (cut_mem y).1,
    expect_le (C := 1) _ (fun y => (abs_of_nonneg (cut_mem y).1).le.trans (cut_mem y).2) _ fun y => (cut_mem y).2⟩

/-- **A hypothesis with another mean loses its edge**, and one with the same mean does not gain any. -/
public theorem blur_leastSquares_le (hf : UnitRewards f) {η θ θ' : H} {a : A}
    (h : expect (f θ a) id = expect (f η a) id) :
    (leastSquares f).blur 1 (f η a) a θ θ'
      ≤ ENNReal.ofReal (Real.exp (-((expect (f θ' a) id - expect (f η a) id) ^ 2 / 2))) := by
  set m := expect (f η a) id with hm
  set δ := expect (f θ' a) id - m with hδ
  let g : ℝ → ℝ := fun y => 2 * max 0 (min y 1) - 1
  have hg : ∀ y, g y ∈ Set.Icc (-1 : ℝ) 1 := fun y =>
    ⟨by simp only [g]; linarith [(cut_mem y).1], by simp only [g]; linarith [(cut_mem y).2]⟩
  have hge : expect (f η a) g = 2 * m - 1 := by
    have h1 : ∀ y : ℝ, |2 * max 0 (min y 1)| ≤ 2 := fun y => by
      rw [abs_of_nonneg (by linarith [(cut_mem y).1])]; linarith [(cut_mem y).2]
    simp only [g, sub_eq_add_neg]
    rw [expect_add_const _ h1, hm, expect_cut (hf η a)]
    simp only [expect, ← tsum_mul_left]
    congr 1
    exact tsum_congr fun y => by ring
  have h1 := lexp_exp_le (f η a) hg (-δ)
  rw [hge] at h1
  calc _ ≤ lexp (f η a) fun y => ENNReal.ofReal (Real.exp (-δ ^ 2)) *
        ENNReal.ofReal (Real.exp (-δ * (2 * m - 1 - g y))) := by
        refine lexp_mono _ fun y hy => le_of_eq ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        have hy1 : max 0 (min y 1) = y := by rw [min_eq_left (hf η a y hy).2, max_eq_right (hf η a y hy).1]
        have hθ : expect (f θ' a) id = m + δ := by rw [hδ]; ring
        simp only [leastSquares, g, hy1, h, hθ]
        ring
    _ ≤ ENNReal.ofReal (Real.exp (-δ ^ 2)) * ENNReal.ofReal (Real.exp ((-δ) ^ 2 / 2)) := by
        rw [lexp_const_mul]; gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring

/-- Rewards and means are bounded. -/
public theorem leastSquares_reward_mem (hf : UnitRewards f) (η : H) (a : A) :
    (leastSquares f).reward η a ∈ Set.Icc (0 : ℝ) 1 := mean_mem (hf η a)

private theorem blur_le_one' (hf : UnitRewards f) {η θ θ' : H} {a : A} (h : expect (f θ a) id = expect (f η a) id) :
    (leastSquares f).blur 1 (f η a) a θ θ' ≤ 1 :=
  (blur_leastSquares_le hf h).trans (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))

/-- **Theorem 1(a), for ever.** `Γ` is the function gap: where the mean of another hypothesis differs, it differs by at
least `Γ`. -/
public theorem regret_leastSquares_le [Fintype H] [Fintype A] (hf : UnitRewards f) {η : H} {Γ : ℝ} (hΓ : 0 < Γ)
    (hg : ∀ η' a, expect (f η' a) id ≠ expect (f η a) id → Γ ≤ |expect (f η' a) id - expect (f η a) id|)
    (hη : ∀ a, ¬ (leastSquares f).Best η a → ∀ η', expect (f η' a) id = expect (f η a) id →
      ¬ (leastSquares f).Best η' a)
    {T₀ : ℕ} {σ : Policy (Option ℝ) A} (hσ : (leastSquares f).IsGreedy T₀ σ) (T : ℕ) :
    (leastSquares f).regret η σ T
      ≤ T₀ + Fintype.card A * (2 / Γ ^ 2 * (Real.log (Fintype.card H) + 1) + 2) := by
  have hy0 : 0 < Γ ^ 2 / 2 := by positivity
  have h := regret_le_log (P := leastSquares f) (η := η) (leastSquares_reward_mem hf) zero_le_one hy0
    (fun η' a => blur_le_one' hf rfl) (fun a ha η' h' => by
      refine (blur_leastSquares_le hf rfl).trans ?_
      have h1 := hg η' a fun h => hη a ha η' h h'
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
      rw [← sq_abs (expect (f η' a) id - _)]
      gcongr) hσ T
  refine h.trans (le_of_eq ?_)
  field_simp

open Classical in
/-- **Stuck from the data, with least squares.** If the best actions of `η'` have the mean that `η'` says, the learner
stays with them for ever with at least the average of `1 - ∑ edge` after the first `T₀` steps. -/
public theorem lead_le_stuck_leastSquares [Fintype H] [DecidableEq H] (hf : UnitRewards f) {η η' : H}
    (h : ∀ a, (leastSquares f).Best η' a → expect (f η' a) id = expect (f η a) id) {T₀ : ℕ}
    {σ : Policy (Option ℝ) A} (hσ : (leastSquares f).IsGreedy T₀ σ) {n : ℕ} (hn : T₀ ≤ n) :
    lexp ((leastSquares f).world.run η σ T₀)
        (fun p => 1 - ∑ θ ∈ Finset.univ.erase η', (leastSquares f).edge 1 η' θ p.2.2)
      ≤ lexp ((leastSquares f).world.run η σ n) fun p => if (leastSquares f).Stuck η' T₀ p.2.2 then 1 else 0 :=
  lead_le_stuck one_pos (fun a ha _ => blur_le_one' hf (h a ha)) hσ hn

end AISafetyAtlas.Learning.Decoys

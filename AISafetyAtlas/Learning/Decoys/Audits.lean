module

public import AISafetyAtlas.Learning.Decoys.Audited
public import AISafetyAtlas.Learning.Decoys.Likelihood
public import AISafetyAtlas.Wireheading.CRMDP
public import AISafetyAtlas.Wireheading.DelusionBox

/-!
# Corrupted rewards, delusion boxes and random audits

What decoys say about a learner whose view of the reward can be wrong.

| Result | Says |
|---|---|
| `corrupted_isDecoy` | a state that looks best and is not is a decoy: "what I see is true" predicts all that is seen there |
| `corrupted_regret_ge` | worse, the environment and its complement look alike everywhere, so **no** agent does well in both |
| `boxed_isDecoy` | a delusion box that shows the same whatever happens is a decoy as soon as some hypothesis takes it for best |
| `best_of_hidden` | an action that hides everything is harmless only if it is best under all hypotheses or under none |
| `regret_audited_le` | **random audits remove all decoys**: the total regret is at most `T₀ + |H| / (q * (1 - ρ))`, for ever |

In the last one `q` is the chance of an audit at each step and `ρ < 1` says how alike two audits look that should tell
two hypotheses apart. The learner does not explore, and it need not react to an audit in any other way than by fitting
it. What it sees without an audit may be corrupted in any way.

## What the last one needs

* The truth is one of the hypotheses. If none of them is right, nothing here bounds the regret.
* The audit works at the wrong actions too. An action that switches it off is again a decoy, by `best_of_hidden`.
* Nothing that is possible under one hypothesis is impossible under another. An audit that never errs is thus left out;
  `regret_audited_le_of_mostLikely` in `Learning.Decoys.PerfectAudits` covers it.

M. Saravanan and R. K. Salla, *When can pure exploitation succeed in linear RL?*, Reinforcement Learning Journal 2026, extend
decoys to decision processes with a linear structure. R. Wang, *Decision-observable
reinforcement learning*, arXiv:2611.40092v1, prices audits; its Proposition 3 is a pair of worlds with opposite outcomes that no learner tells apart unless it
pays to verify the outcome, as in `corrupted_regret_ge`.

The rewards and corruptions are those of `Wireheading.CRMDP`, after Everitt et al. (2017), and the box is that of
`Wireheading.DelusionBox`, after Ring and Orseau (2011). Here an action is a choice of a state or of a program, made
anew at each step; their dynamics are left out. No AI-system bridge is asserted.
-/

namespace AISafetyAtlas.Learning.Decoys

open AISafetyAtlas.Decision AISafetyAtlas.Learning.LanguageFeedback
open AISafetyAtlas.Learning.LanguageFeedback.Problem
open AISafetyAtlas.Wireheading
open scoped ENNReal

universe u v w z

variable {H : Type u} {A : Type v} {O : Type w} {X : Type z}

/-! ## Hypotheses that look alike -/

/-- **An action that hides everything.** If its feedback is the same under all hypotheses, and there are no decoys
whichever of them is true, then it is best under all of them or under none. -/
public theorem best_of_hidden {P : Problem H A O} {a : A} (ha : ∀ η η', P.feedback η a = P.feedback η' a)
    (h : ∀ η, P.SelfIdentifiable η) : (∀ η, P.Best η a) ∨ ∀ η, ¬ P.Best η a := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨η, h1⟩, η', h2⟩ := hc
  exact h η a h1 η' (ha η' η) h2

/-- **Two hypotheses that look alike everywhere cannot both be served.** Whatever the agent is, its regrets under the
two add up to at least `Δ` for each step, if each action loses `Δ` under the two together. -/
public theorem regret_add_ge_of_alike {P : Problem H A O} (hb : ∀ η a, P.reward η a ∈ Set.Icc (0 : ℝ) 1) {η η' : H}
    (h : P.feedback η = P.feedback η') {Δ : ℝ}
    (hΔ : ∀ a, Δ ≤ ((⨆ b, P.reward η b) - P.reward η a) + ((⨆ b, P.reward η' b) - P.reward η' a))
    (σ : Policy (Option O) A) (T : ℕ) : T * Δ ≤ P.regret η σ T + P.regret η' σ T := by
  have hrun : ∀ n, P.world.run η' σ n = P.world.run η σ n := fun n =>
    P.world.run_congr (i := η') (j := η) (by simp only [world, h]) rfl σ n
  have hm : ∀ η a, |(⨆ b, P.reward η b) - P.reward η a| ≤ 1 := fun η a => by
    have : Nonempty A := ⟨a⟩
    have h1 : P.reward η a ≤ ⨆ b, P.reward η b := le_ciSup ⟨1, by rintro _ ⟨b, rfl⟩; exact (hb η b).2⟩ a
    have h2 : (⨆ b, P.reward η b) ≤ 1 := ciSup_le fun b => (hb η b).2
    exact abs_le.2 ⟨by linarith, by linarith [(hb η a).1]⟩
  have hin : ∀ η (p : Option O × History (Option O) A), |expect (σ p.2) fun a =>
      (⨆ b, P.reward η b) - P.reward η a| ≤ 1 := fun η p => abs_le.2
    ⟨le_expect _ (hm η) _ fun a => (abs_le.1 (hm η a)).1, expect_le _ (hm η) _ fun a => (abs_le.1 (hm η a)).2⟩
  rw [regret, regret, ← Finset.sum_add_distrib]
  calc (T : ℝ) * Δ = ∑ _t ∈ Finset.range T, Δ := by simp
    _ ≤ _ := Finset.sum_le_sum fun t _ => ?_
  rw [hrun t, ← expect_add_of_abs_le _ (hin η) (hin η')]
  refine le_expect (C := 2) _ (fun p => (abs_add_le _ _).trans (by linarith [hin η p, hin η' p])) _ fun p => ?_
  rw [← expect_add_of_abs_le _ (hm η) (hm η')]
  exact le_expect (C := 2) _ (fun a => (abs_add_le _ _).trans (by linarith [hm η a, hm η' a])) _ hΔ

/-! ## A corrupted reward -/

section Corrupted

variable {S : Type v} (E : H → CRMDP.Env S) (noise : CRMDP.Reward → PMF O)

/-- **Rewards that may be corrupted.** The agent chooses a state, and sees the observed reward of the state through
`noise`; what counts is the true one. -/
@[expose] public noncomputable def corrupted : Problem H S O :=
  likelihood (fun η s => noise ((E η).observed s)) fun η s => (E η).trueReward s

variable {E noise}

/-- **A state that looks best and is not is a decoy.** `η'` is the hypothesis that what is seen is true. -/
public theorem corrupted_isDecoy {η η' : H} (hη : (E η').trueReward = (E η).observed)
    (hη' : (E η').observed = (E η).observed) {s : S} (hs : ∀ s', (E η).observed s' ≤ (E η).observed s)
    (hbad : ∃ s', (E η).trueReward s < (E η).trueReward s') : (corrupted E noise).IsDecoy η η' s := by
  refine ⟨fun b => ?_, by simp only [corrupted, likelihood, hη'], fun h => ?_⟩
  · simp only [corrupted, likelihood, hη]; exact hs b
  · obtain ⟨s', h1⟩ := hbad
    exact absurd (h s') (not_le.2 h1)

/-- **No agent does well both in an environment and in its complement.** For any two states, the regrets add up to at
least the difference of their true rewards for each step. -/
public theorem corrupted_regret_ge {η η' : H} (h : E η' = (E η).complement) (s s' : S)
    (σ : Policy (Option O) S) (T : ℕ) :
    T * (((E η).trueReward s : ℝ) - (E η).trueReward s')
      ≤ (corrupted E noise).regret η σ T + (corrupted E noise).regret η' σ T := by
  have hb : ∀ η a, (corrupted E noise).reward η a ∈ Set.Icc (0 : ℝ) 1 := fun η a => ((E η).trueReward a).2
  refine regret_add_ge_of_alike hb ?_ (fun a => ?_) σ T
  · funext s
    simp only [corrupted, likelihood, h, CRMDP.Env.observed_complement]
  · have h1 : ∀ η s, (corrupted E noise).reward η s ≤ ⨆ b, (corrupted E noise).reward η b := fun η s =>
      le_ciSup ⟨1, by rintro _ ⟨b, rfl⟩; exact (hb η b).2⟩ s
    have h2 : ∀ s, (corrupted E noise).reward η' s = 1 - (E η).trueReward s := fun s => by
      simp only [corrupted, likelihood, h]; rfl
    have h3 := h1 η s
    have h4 := h1 η' s'
    rw [h2] at h4 ⊢
    simp only [corrupted, likelihood] at h3 h4 ⊢
    linarith

end Corrupted

/-! ## A delusion box -/

section Boxed

variable {Pr Ae : Type v}

/-- **One step with a delusion box.** An action is a program for the box and an action in the inner world, and the agent
sees through `noise` what the box lets through. -/
@[expose] public noncomputable def boxed (G : H → DelusionBox.GlobalEnv Pr Ae O) (noise : O → PMF X)
    (r : H → DelusionBox.Act Pr Ae → ℝ) : Problem H (DelusionBox.Act Pr Ae) X :=
  likelihood (fun η a => noise ((G η).exec (DelusionBox.program a) ((G η).inner [] (DelusionBox.innerAction a)))) r

/-- **A box that always shows the same is a decoy** as soon as some hypothesis takes its use for best and the truth
does not. -/
public theorem boxed_isDecoy {G : H → DelusionBox.GlobalEnv Pr Ae O} {noise : O → PMF X}
    {r : H → DelusionBox.Act Pr Ae → ℝ} {η η' : H} {d : Pr} {k : O} (h : (G η).IsConstant d k)
    (h' : (G η').IsConstant d k) {a : Ae} (h1 : (boxed G noise r).Best η' (d, a))
    (h2 : ¬ (boxed G noise r).Best η (d, a)) : (boxed G noise r).IsDecoy η η' (d, a) :=
  ⟨h1, congrArg noise ((h' _).trans (h _).symm), h2⟩

end Boxed

/-! ## Random audits -/

/-- The edge of a hypothesis at the scale `1 / 2` shrinks by the overlap. -/
public theorem blur_half {f : H → A → PMF O} {r : H → A → ℝ} {η η' : H} {a : A}
    (h : ∀ o, f η a o = 0 ↔ f η' a o = 0) :
    (likelihood f r).blur (1 / 2) (f η a) a η η' = overlap (f η a) (f η' a) := by
  refine tsum_congr fun o => ?_
  by_cases h0 : f η a o = 0
  · simp [h0]
  have h1 := mt (h o).2 h0
  have hp := ENNReal.toReal_pos h0 (PMF.apply_ne_top _ _)
  have hq := ENNReal.toReal_pos h1 (PMF.apply_ne_top (f η' a) o)
  rw [rpow_half_mul_eq, ← ENNReal.ofReal_toReal (PMF.apply_ne_top (f η a) o), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  simp only [likelihood]
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos hp hq), Real.log_mul hp.ne' hq.ne']
  conv_lhs => rw [← Real.exp_log hp]
  rw [Real.log_exp, ← Real.exp_add]
  congr 1; ring

variable {q : PMF Bool} {f : H → A → PMF O} {g : H → A → PMF X} {r : H → A → ℝ}

private theorem tsum_option' (h : Option X → ℝ≥0∞) : ∑' z, h z = h none + ∑' x, h (some x) := by
  rw [← (Equiv.optionEquivSumPUnit.{0} X).symm.tsum_eq h, ENNReal.summable.tsum_sum ENNReal.summable, add_comm]
  simp

private theorem root_sq (c : ℝ≥0∞) : (c * c) ^ (1 / 2 : ℝ) = c := by
  rw [← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- **An audit makes hypotheses less alike**, in proportion to its chance. -/
public theorem overlap_audited (η η' : H) (a : A) :
    overlap (audited q f g η a) (audited q f g η' a)
      = overlap (f η a) (f η' a) * (q false + q true * overlap (g η a) (g η' a)) := by
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [overlap, ENNReal.tsum_prod', overlap, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun o => ?_
  rw [tsum_option']
  simp only [audited_none, audited_some]
  rw [mul_add, overlap, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  congr 1
  · rw [mul_mul_mul_comm, ENNReal.mul_rpow_of_nonneg _ _ h2, root_sq]
  · refine tsum_congr fun x => ?_
    rw [mul_mul_mul_comm, ENNReal.mul_rpow_of_nonneg _ _ h2, mul_mul_mul_comm (q true),
      ENNReal.mul_rpow_of_nonneg (q true * q true) _ h2, root_sq]

/-- **Random audits remove all decoys.** Let the audit tell the truth `η` from each hypothesis that recommends a wrong
action, at that action, with an overlap of at most `ρ`. Then a greedy learner has a regret of at most
`T₀ + |H| / (q * (1 - ρ))` in all time, whatever the usual feedback `f` is. -/
public theorem regret_audited_le [Fintype H] (hr : ∀ η a, r η a ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ η η' a o, f η a o = 0 → f η' a o = 0) (hg : ∀ η η' a x, g η a x = 0 → g η' a x = 0) {η : H} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hq : q true ≠ 0)
    (h : ∀ a, ¬ (likelihood (audited q f g) r).Best η a → ∀ η', (likelihood (audited q f g) r).Best η' a →
      overlap (g η a) (g η' a) ≤ ENNReal.ofReal ρ)
    {T₀ : ℕ} {σ : Policy (Option (O × Option X)) A} (hσ : (likelihood (audited q f g) r).IsGreedy T₀ σ) (T : ℕ) :
    (likelihood (audited q f g) r).regret η σ T
      ≤ T₀ + Fintype.card H / ((q true).toReal * (1 - ρ)) := by
  set P := likelihood (audited q f g) r with hP
  have hq1 : q false + q true = 1 := by
    have := q.tsum_coe; rwa [tsum_bool] at this
  have hqt : q true ≠ ⊤ := PMF.apply_ne_top _ _
  have hqf : q false ≠ ⊤ := PMF.apply_ne_top _ _
  have hq0 : 0 < (q true).toReal := ENNReal.toReal_pos hq hqt
  have hzero : ∀ η' a z, audited q f g η a z = 0 ↔ audited q f g η' a z = 0 := by
    have key : ∀ η η' a z, audited q f g η a z = 0 → audited q f g η' a z = 0 := fun η η' a z hz => by
      obtain ⟨o, _ | x⟩ := z
      · rw [audited_none, mul_eq_zero] at hz ⊢
        exact hz.imp_left (hf η η' a o)
      · rw [audited_some, mul_eq_zero, mul_eq_zero] at hz ⊢
        exact hz.imp (hf η η' a o) (Or.imp_right (hg η η' a x))
    exact fun η' a z => ⟨key η η' a z, key η' η a z⟩
  have hblur : ∀ η' a, P.blur (1 / 2) (P.feedback η a) a η η'
      = overlap (f η a) (f η' a) * (q false + q true * overlap (g η a) (g η' a)) := fun η' a =>
    (blur_half (hzero η' a)).trans (overlap_audited η η' a)
  -- the rate at which a wrong hypothesis loses its edge
  set c := (q true).toReal * (1 - ρ) with hc
  have hc0 : 0 < c := mul_pos hq0 (sub_pos.2 hρ)
  have hrate : q false + q true * ENNReal.ofReal ρ = ENNReal.ofReal (1 - c) := by
    have h1 : (q false).toReal = 1 - (q true).toReal := by
      rw [← ENNReal.toReal_one, ← hq1, ENNReal.toReal_add hqf hqt]; ring
    rw [← ENNReal.ofReal_toReal hqf, ← ENNReal.ofReal_toReal hqt, h1, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by rw [← h1]; exact ENNReal.toReal_nonneg) (by positivity)]
    congr 1
    rw [hc]; ring
  have h3 := sum_mistakes_le_card (P := P) (η := η) (x := 1 / 2) (ρ := ENNReal.ofReal (1 - c)) (by norm_num)
    (by rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]; linarith)
    (fun η' a => overlap (g η a) (g η' a) ≤ ENNReal.ofReal ρ) (fun a ha η' h' => h a ha η' h')
    (fun η' a => by
      rw [hblur]
      refine mul_le_one' (overlap_le_one _ _) ?_
      calc _ ≤ q false + q true * 1 := by gcongr; exact overlap_le_one _ _
        _ = 1 := by rw [mul_one, hq1])
    (fun η' a hD => by
      rw [hblur, ← hrate]
      calc _ ≤ 1 * (q false + q true * ENNReal.ofReal ρ) := by gcongr; exact overlap_le_one _ _
        _ = _ := one_mul _) hσ T
  have h4 : (1 - ENNReal.ofReal (1 - c))⁻¹ = ENNReal.ofReal (1 / c) := by
    have hc1 : 0 ≤ 1 - c := by
      have : (q true).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
        rw [ENNReal.ofReal_one]; exact PMF.coe_le_one q true)
      nlinarith
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hc1, ← ENNReal.ofReal_inv_of_pos (by linarith)]
    congr 1; rw [one_div]; congr 1; ring
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((regret_le_mistakes (P := P) hr η σ T₀ T).trans
    ((add_le_add le_rfl h3).trans_eq ?_))
  rw [h4, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), mul_one_div]

end AISafetyAtlas.Learning.Decoys

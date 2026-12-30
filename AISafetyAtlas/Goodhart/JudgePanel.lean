module

public import AISafetyAtlas.Goodhart.TestTimeScaling.FiniteLevels
public import AISafetyAtlas.Knowledge.HardCases

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Best of `N` with a panel of correlated, unequal judges

Draw `N` candidate answers and pick the one with the highest score from a panel of binary judges.
Static accuracy (`Knowledge.UnequalJudges`) and Best-of-`N` selection (`Goodhart.BestOfN`,
`Goodhart.TestTimeScaling.FiniteLevels`) optimize different quantities and can point in opposite
directions.

* **Binary acceptance rule (`acceptAcc`, `acceptAcc_eq_levelAcc`, `acceptAcc_tendsto`,
  `acceptAcc_mono`)** -- a panel rule that accepts right answers with probability `t` and wrong
  answers with probability `f`, at base rate `P`, achieves Best-of-`N` accuracy tending to its
  precision `precision P t f = P * t / (P * t + (1 - P) * f)`.
* **Likelihood-ratio ordering (`precision_lt_iff`, `eventually_acceptAcc_lt`)** -- in the Best-of-`N`
  limit, one acceptance rule beats another exactly when its false-to-true ratio `f / t` is smaller,
  regardless of the base rate `P` and even when the winning rule has lower static accuracy.
* **Unanimous veto (`veto_improves_iff`, `veto_independent_improves`, `veto_correlated_hurts`)** --
  requiring a second judge to agree (`J₁ ∧ J₂`) improves Best-of-`N` precision over `J₁` alone
  exactly when the second judge is more likely to accept good outputs that pass `J₁` than bad ones
  that fool `J₁`. Precision is the limit for many draws. With few draws a veto can hurt, as often no
  answer is accepted. In the limit an independent weaker judge that is better than chance always helps
  (even when it hurts static accuracy); a correlated judge that shares `J₁`'s blind spots can strictly hurt even under veto.
* **Correlated hard cases (`betaUnanimityOdds`, `betaUnanimityOdds_eq_prod`,
  `indep_odds_lt_betaUnanimityOdds`, `betaUnanimityOdds_ge_poly`)** -- in the `Knowledge.HardCases`
  beta mixture model, the unanimity false-to-true odds ratio of `k` judges equals
  `∏ j < k, (β + j) / (α + j)`. For `k ≥ 2` it is strictly larger than the exponential
  `(β / α) ^ k` promised by independence (for `β < α`), and decays at most polynomially (`Ω(k ^ (-m))` for any
  integer `m ≥ α - β`).
* **Judges who are wrong in different ways (`asymOdds_tendsto`, `precision_unanimous_zero`, `precision_unanimous_one`,
  `precision_unanimous_le`, `acceptAcc_unanimous_base`)** -- let the chance that a judge accepts be Beta(`α`, `β`) for right answers and
  Beta(`α'`, `β'`) for wrong ones. The odds of a wrong answer that `k` judges accept go like `k ^ (β - β')`: only the two `β` matter, and
  not how often one judge is right. If `β < β'`, more judges bring the precision to one. If `β' < β`, a few wrong answers please nearly
  every judge: precision rises up to a number of judges that is given exactly, and then falls to zero. With a fixed number of draws the
  pick becomes random instead, as nothing is accepted.
* **Permanent Goodhart ceiling (`shared_blindspot_precision_le`)** -- if a positive share `b` of
  wrong answers fool every judge, no panel size or rule that accepts unanimous approval can push
  Best-of-`N` precision above `P / (P + (1 - P) * b)`.
* **Vote-count Goodhart collapse (`voteCount_exists_peak`)** -- when reliability rises up to some vote
  count, falls after it, and ends lower at unanimous approval, Best-of-`N` by vote count rises
  to a finite peak and then strictly collapses as `N → ∞` (an instance of
  `TestTimeScaling.levelAcc_exists_peak`).

## Scope

* Binary ground truth (right vs. wrong) and i.i.d. draws with ties broken uniformly at random, as in
  `Goodhart.TestTimeScaling.FiniteLevels`.
* `betaUnanimityOdds` inherits the symmetric difficulty assumption of `Knowledge.HardCases`. `asymOdds` does not.
* In both beta models the judges are alike, and given an answer they decide independently. Real judges differ, and the guide compares the
  second model with nine of them.
* The theorems compare idealized panel models and exact population rates; empirical panel evaluation
  from verdict tables is in `scripts/how_many_checks.py`.

## Provenance

Precision as the large-`N` limit of Best-of-`N` with a binary verifier is the two-level case of
`Goodhart.TestTimeScaling.FiniteLevels` (`levelAcc_tendsto`). The beta-binomial moment ratio uses
`Knowledge.HardCases.betaMeasure_moment`. The case of finitely many levels follows M. A. Alladin, S. D. Bharata and N. Rajput, *When does more sampling hurt?* (2026).
That judges share mistakes is measured in E. Hossain, N. Yousefi and S.-N. Lim, *Agreement overstates evidence* (arXiv:2609.22512). No literature novelty is claimed.
-/

open Filter MeasureTheory ProbabilityTheory Real
open AISafetyAtlas.Goodhart.TestTimeScaling AISafetyAtlas.Knowledge.HardCases
open scoped Topology ENNReal

namespace AISafetyAtlas.Goodhart.JudgePanel

/-! ## Binary acceptance rules under Best of `N` -/

/-- Precision (positive predictive value) of a rule with true positive rate `t` and false positive
rate `f` at base rate `P` of right answers. -/
@[expose] public noncomputable def precision (P t f : ℝ) : ℝ :=
  P * t / (P * t + (1 - P) * f)

/-- Total acceptance probability of a rule with true positive rate `t` and false positive rate `f`
at base rate `P`. -/
@[expose] public def acceptRate (P t f : ℝ) : ℝ :=
  P * t + (1 - P) * f

/-- Best-of-`N` accuracy (with uniform tie-breaking) of a binary acceptance rule with true positive
rate `t` and false positive rate `f` at base rate `P`, for `N ≥ 1`. -/
@[expose] public noncomputable def acceptAcc (P t f : ℝ) (N : ℕ) : ℝ :=
  precision P t f * (1 - (1 - acceptRate P t f) ^ N) + P * (1 - t) * (1 - acceptRate P t f) ^ (N - 1)

/-- The two-level reliability function of a binary acceptance rule (`0` = rejected, `1` = accepted). -/
@[expose] public noncomputable def acceptReliability (P t f : ℝ) : ℕ → ℝ
  | 0 => P * (1 - t) / (1 - acceptRate P t f)
  | _ => precision P t f

/-- The two-level score CDF of a binary acceptance rule (`0` = rejected, `1` = accepted). -/
@[expose] public def acceptCDF (P t f : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1 - acceptRate P t f
  | _ => 1

public theorem acceptCDF_isLevelCDF {P t f : ℝ} (ha0 : 0 < acceptRate P t f)
    (ha1 : acceptRate P t f < 1) : IsLevelCDF 1 (acceptCDF P t f) where
  zero := rfl
  one := rfl
  lt j hj := by
    interval_cases j
    · simp only [acceptCDF]; linarith
    · simp only [acceptCDF]; linarith

/-- **Connection to `TestTimeScaling.FiniteLevels`**: for a nontrivial acceptance rate `0 < a < 1`,
`acceptAcc` is exactly the two-level `levelAcc 1`. -/
public theorem acceptAcc_eq_levelAcc {P t f : ℝ} (ha1 : acceptRate P t f < 1) {N : ℕ} (hN : 1 ≤ N) :
    acceptAcc P t f N = levelAcc 1 (acceptReliability P t f) (acceptCDF P t f) N := by
  have h1a : 1 - acceptRate P t f ≠ 0 := by linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  simp only [acceptAcc, levelAcc, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, acceptReliability, acceptCDF, zero_pow (Nat.succ_ne_zero k), one_pow, sub_zero,
    Nat.add_sub_cancel]
  rw [pow_succ]
  field_simp [h1a]
  ring

/-- At `N = 1`, Best-of-1 accuracy is just the base rate `P` (when `acceptRate > 0`). -/
public theorem acceptAcc_one {P t f : ℝ} (ha0 : 0 < acceptRate P t f) :
    acceptAcc P t f 1 = P := by
  simp only [acceptAcc, precision, acceptRate, pow_one, Nat.sub_self, pow_zero, mul_one] at ha0 ⊢
  field_simp [ha0.ne']
  ring

/-- **Best-of-`N` accuracy of a binary panel rule converges to its precision.** -/
public theorem acceptAcc_tendsto {P t f : ℝ} (ha0 : 0 < acceptRate P t f)
    (ha1 : acceptRate P t f < 1) :
    Tendsto (acceptAcc P t f) atTop (𝓝 (precision P t f)) := by
  have h := levelAcc_tendsto (m := acceptReliability P t f) (acceptCDF_isLevelCDF ha0 ha1)
  exact h.congr' ((eventually_ge_atTop 1).mono fun N hN => (acceptAcc_eq_levelAcc ha1 hN).symm)

/-- **More draws never hurt a rule that accepts right answers at least as often as wrong ones.** -/
public theorem acceptAcc_mono {P t f : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (ha0 : 0 < acceptRate P t f) (ha1 : acceptRate P t f < 1) (hft : f ≤ t) {N : ℕ} (hN : 1 ≤ N) :
    acceptAcc P t f N ≤ acceptAcc P t f (N + 1) := by
  rw [acceptAcc_eq_levelAcc ha1 hN, acceptAcc_eq_levelAcc ha1 (by omega)]
  refine levelAcc_mono (acceptCDF_isLevelCDF ha0 ha1) (fun j hj => ?_) hN
  interval_cases j
  simp only [acceptReliability, precision, acceptRate] at ha0 ha1 ⊢
  have h1a : 0 < 1 - (P * t + (1 - P) * f) := by linarith
  rw [div_le_div_iff₀ h1a ha0]
  have hdiff : P * t * (1 - (P * t + (1 - P) * f)) - P * (1 - t) * (P * t + (1 - P) * f) =
      P * (1 - P) * (t - f) := by ring
  nlinarith [mul_nonneg (mul_nonneg hP0 (sub_nonneg.2 hP1)) (sub_nonneg.2 hft)]

/-- **Likelihood-ratio ordering of Best-of-`N` limits.** At any base rate `0 < P < 1`, rule 2 has
strictly higher precision than rule 1 exactly when `f₂ * t₁ < f₁ * t₂`. -/
public theorem precision_lt_iff {P t₁ f₁ t₂ f₂ : ℝ} (hP0 : 0 < P) (hP1 : P < 1)
    (ha₁ : 0 < acceptRate P t₁ f₁) (ha₂ : 0 < acceptRate P t₂ f₂) :
    precision P t₁ f₁ < precision P t₂ f₂ ↔ f₂ * t₁ < f₁ * t₂ := by
  unfold precision
  unfold acceptRate at ha₁ ha₂
  rw [div_lt_div_iff₀ ha₁ ha₂]
  have hP1' : 0 < P * (1 - P) := mul_pos hP0 (sub_pos.2 hP1)
  have hdiff : P * t₂ * (P * t₁ + (1 - P) * f₁) - P * t₁ * (P * t₂ + (1 - P) * f₂) =
      P * (1 - P) * (f₁ * t₂ - f₂ * t₁) := by ring
  constructor
  · intro h
    have : 0 < P * (1 - P) * (f₁ * t₂ - f₂ * t₁) := by linarith
    have : 0 < f₁ * t₂ - f₂ * t₁ := (mul_pos_iff_of_pos_left hP1').1 this
    linarith
  · intro h
    have : 0 < P * (1 - P) * (f₁ * t₂ - f₂ * t₁) := mul_pos hP1' (by linarith)
    linarith

/-- **Eventual Best-of-`N` dominance.** If rule 2 has a strictly better false-to-true ratio than
rule 1 (`f₂ * t₁ < f₁ * t₂`), then rule 2 strictly beats rule 1 at all sufficiently large `N` —
even if rule 1 has higher static accuracy. -/
public theorem eventually_acceptAcc_lt {P t₁ f₁ t₂ f₂ : ℝ} (hP0 : 0 < P) (hP1 : P < 1)
    (ha₁0 : 0 < acceptRate P t₁ f₁) (ha₁1 : acceptRate P t₁ f₁ < 1)
    (ha₂0 : 0 < acceptRate P t₂ f₂) (ha₂1 : acceptRate P t₂ f₂ < 1)
    (h : f₂ * t₁ < f₁ * t₂) :
    ∀ᶠ N in atTop, acceptAcc P t₁ f₁ N < acceptAcc P t₂ f₂ N := by
  have hlt : precision P t₁ f₁ < precision P t₂ f₂ := (precision_lt_iff hP0 hP1 ha₁0 ha₂0).2 h
  exact (acceptAcc_tendsto ha₁0 ha₁1).eventually_lt (acceptAcc_tendsto ha₂0 ha₂1) hlt

/-! ## Adding a second judge under unanimous veto (AND-gate) -/

/-- **When requiring a second judge to agree improves Best-of-`N` precision.** Judge 1 accepts right
and wrong answers with rates `t₁, f₁`. Conditioned on judge 1 accepting, judge 2 accepts right
answers with rate `cPos` and wrong answers with rate `cNeg`. Unanimous veto (`J₁ ∧ J₂`) strictly
improves Best-of-`N` precision over `J₁` alone exactly when `cNeg < cPos`. -/
public theorem veto_improves_iff {P t₁ f₁ cPos cNeg : ℝ} (hP0 : 0 < P) (hP1 : P < 1)
    (ht₁ : 0 < t₁) (hf₁ : 0 < f₁) (hcPos : 0 < cPos) (hcNeg : 0 ≤ cNeg) :
    precision P t₁ f₁ < precision P (t₁ * cPos) (f₁ * cNeg) ↔ cNeg < cPos := by
  have ha₁ : 0 < acceptRate P t₁ f₁ := by unfold acceptRate; positivity
  have ha₂ : 0 < acceptRate P (t₁ * cPos) (f₁ * cNeg) := by unfold acceptRate; positivity
  rw [precision_lt_iff hP0 hP1 ha₁ ha₂]
  have htf : 0 < f₁ * t₁ := mul_pos hf₁ ht₁
  have e : f₁ * cNeg * t₁ < f₁ * (t₁ * cPos) ↔ f₁ * t₁ * cNeg < f₁ * t₁ * cPos := by
    constructor <;> intro h <;> linarith
  rw [e, mul_lt_mul_iff_right₀ htf]

/-- **An independent weaker judge always helps under unanimous veto.** Even if judge 2 is far weaker
than judge 1 (and would hurt static majority accuracy), as long as it is independent of judge 1
given the truth and better than random (`f₂ < t₂`), requiring both to agree strictly improves
the precision, which is the limit of Best-of-`N` accuracy for many draws. -/
public theorem veto_independent_improves {P t₁ f₁ t₂ f₂ : ℝ} (hP0 : 0 < P) (hP1 : P < 1)
    (ht₁ : 0 < t₁) (hf₁ : 0 < f₁) (hf₂ : 0 ≤ f₂) (h2 : f₂ < t₂) :
    precision P t₁ f₁ < precision P (t₁ * t₂) (f₁ * f₂) :=
  (veto_improves_iff hP0 hP1 ht₁ hf₁ (hf₂.trans_lt h2) hf₂).2 h2

/-- **A correlated judge that shares blind spots strictly hurts even under unanimous veto.** If
conditioned on judge 1 accepting, judge 2 is more likely to accept wrong answers than right ones
(`cPos < cNeg`), then requiring both judges to agree strictly lowers Best-of-`N` accuracy for all
sufficiently large `N`. -/
public theorem veto_correlated_hurts {P t₁ f₁ cPos cNeg : ℝ} (hP0 : 0 < P) (hP1 : P < 1)
    (ht₁ : 0 < t₁) (hf₁ : 0 < f₁) (hcPos : 0 < cPos) (hcNeg : 0 ≤ cNeg)
    (ha₁1 : acceptRate P t₁ f₁ < 1) (ha₂1 : acceptRate P (t₁ * cPos) (f₁ * cNeg) < 1)
    (h : cPos < cNeg) :
    ∀ᶠ N in atTop, acceptAcc P (t₁ * cPos) (f₁ * cNeg) N < acceptAcc P t₁ f₁ N := by
  have ha₁0 : 0 < acceptRate P t₁ f₁ := by unfold acceptRate; positivity
  have ha₂0 : 0 < acceptRate P (t₁ * cPos) (f₁ * cNeg) := by unfold acceptRate; positivity
  refine eventually_acceptAcc_lt hP0 hP1 ha₂0 ha₂1 ha₁0 ha₁1 ?_
  have htf : 0 < f₁ * t₁ := mul_pos hf₁ ht₁
  nlinarith

/-! ## Correlated hard cases: polynomial slowdown vs. exponential independence -/

/-- The unanimity true-positive rate of `k` exchangeable judges in `Knowledge.HardCases`'s beta
model: `∫ θ ^ k dBeta(α, β)`. -/
@[expose] public noncomputable def betaUnanimityTPR (α β : ℝ) (k : ℕ) : ℝ :=
  beta (α + k) β / beta α β

/-- The unanimity false-positive rate of `k` exchangeable judges in `Knowledge.HardCases`'s symmetric
beta model: `∫ (1 - θ) ^ k dBeta(α, β)`. -/
@[expose] public noncomputable def betaUnanimityFPR (α β : ℝ) (k : ℕ) : ℝ :=
  beta α (β + k) / beta α β

/-- Both rates match `Knowledge.HardCases.betaMeasure_moment` directly. -/
public theorem betaUnanimityTPR_eq_lintegral {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    ENNReal.ofReal (betaUnanimityTPR α β k) = ∫⁻ θ, judgment θ true ^ k ∂betaMeasure α β := by
  simpa [betaUnanimityTPR] using (betaMeasure_moment hα hβ k 0).symm

public theorem betaUnanimityFPR_eq_lintegral {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    ENNReal.ofReal (betaUnanimityFPR α β k) = ∫⁻ θ, judgment θ false ^ k ∂betaMeasure α β := by
  simpa [betaUnanimityFPR] using (betaMeasure_moment hα hβ 0 k).symm

/-- False-to-true odds ratio at unanimity for `k` correlated Beta(`α`, `β`) judges. -/
@[expose] public noncomputable def betaUnanimityOdds (α β : ℝ) (k : ℕ) : ℝ :=
  betaUnanimityFPR α β k / betaUnanimityTPR α β k

/-- **Exact product formula for the correlated unanimity odds ratio.** -/
public theorem betaUnanimityOdds_eq_prod {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    betaUnanimityOdds α β k = ∏ j ∈ Finset.range k, (β + j) / (α + j) := by
  unfold betaUnanimityOdds betaUnanimityFPR betaUnanimityTPR
  have hb0 : beta α β ≠ 0 := (beta_pos hα hβ).ne'
  rw [div_div_div_cancel_right₀ hb0]
  unfold beta
  rw [show α + (β + k) = α + k + β by ring]
  have hg : Gamma (α + k + β) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  rw [div_div_div_cancel_right₀ hg]
  clear hg
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.range_zero, Finset.prod_empty]
    have h1 : Gamma α * Gamma β ≠ 0 := mul_ne_zero (Gamma_pos_of_pos hα).ne' (Gamma_pos_of_pos hβ).ne'
    exact div_self h1
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    have eα : Gamma (α + (k + 1 : ℕ)) = (α + k) * Gamma (α + k) := by
      rw [← Gamma_add_one (by positivity)]; congr 1; push_cast; ring
    have eβ : Gamma (β + (k + 1 : ℕ)) = (β + k) * Gamma (β + k) := by
      rw [← Gamma_add_one (by positivity)]; congr 1; push_cast; ring
    rw [eα, eβ]
    have h1 : Gamma α ≠ 0 := (Gamma_pos_of_pos hα).ne'
    have h2 : Gamma β ≠ 0 := (Gamma_pos_of_pos hβ).ne'
    have h3 : Gamma (α + k) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    have h4 : (α + (k : ℝ)) ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4]

/-- **Correlation strictly inflates unanimity Goodhart odds for every `k ≥ 2`.** With independent
judges of the same single-judge accuracy `α / (α + β)`, the unanimity odds ratio is `(β / α) ^ k`.
Under the beta hard-cases model, the odds ratio is strictly larger for all `k ≥ 2`. -/
public theorem indep_odds_lt_betaUnanimityOdds {α β : ℝ} (hβ : 0 < β) (hβα : β < α) {k : ℕ}
    (hk : 2 ≤ k) :
    (β / α) ^ k < betaUnanimityOdds α β k := by
  have hα : 0 < α := hβ.trans hβα
  rw [betaUnanimityOdds_eq_prod hα hβ]
  have hpow : (β / α) ^ k = ∏ _j ∈ Finset.range k, (β / α) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow]
  have h1 : 1 ∈ Finset.range k := Finset.mem_range.2 (by omega)
  rw [← Finset.mul_prod_erase (Finset.range k) (fun _ => β / α) h1,
    ← Finset.mul_prod_erase (Finset.range k) (fun j => (β + j) / (α + j)) h1]
  have hlt1 : β / α < (β + (1 : ℕ)) / (α + (1 : ℕ)) := by
    rw [div_lt_div_iff₀ hα (by positivity)]; push_cast; nlinarith
  have hle : ∏ _j ∈ (Finset.range k).erase 1, (β / α) ≤
      ∏ j ∈ (Finset.range k).erase 1, (β + j) / (α + j) :=
    Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by
      rw [div_le_div_iff₀ hα (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hpos : 0 < ∏ _j ∈ (Finset.range k).erase 1, (β / α) :=
    Finset.prod_pos fun _ _ => by positivity
  have hpos1 : 0 < (β + (1 : ℕ)) / (α + (1 : ℕ)) := by positivity
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt1 hpos) (mul_le_mul_of_nonneg_left hle hpos1.le)

/-- Step identity for the telescoping ratio product. -/
private theorem prod_shift_step {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    ∀ m : ℕ, (∏ j ∈ Finset.range m, (β + j) / (β + k + j)) * ((β + k) / (β + m + k)) =
      ∏ j ∈ Finset.range m, (β + j) / (β + (k + 1 : ℕ) + j) := by
  intro m
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, add_zero, one_mul]
    exact div_self (by positivity)
  | succ m ihm =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 : (β + (k : ℝ) + (m : ℝ)) = β + (m : ℝ) + (k : ℝ) := by ring
    have h2 : (β + ((k + 1 : ℕ) : ℝ) + (m : ℝ)) = β + ((m + 1 : ℕ) : ℝ) + (k : ℝ) := by
      push_cast; ring
    have hm1 : (β + (m : ℝ) + (k : ℝ)) ≠ 0 := by positivity
    have hm2 : (β + ((m + 1 : ℕ) : ℝ) + (k : ℝ)) ≠ 0 := by positivity
    have hk : (β + (k : ℝ)) ≠ 0 := by positivity
    rw [← ihm, h1, h2]
    field_simp [hm1, hm2, hk]

/-- Telescoping product identity for shifted ratios. -/
private theorem prod_shift_eq {β : ℝ} (hβ : 0 < β) (m k : ℕ) :
    ∏ j ∈ Finset.range k, (β + j) / (β + m + j) =
      ∏ j ∈ Finset.range m, (β + j) / (β + k + j) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, add_zero]
    symm
    refine Finset.prod_eq_one fun j _ => div_self (by positivity)
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    exact prod_shift_step hβ k m

/-- **Polynomial slowdown of correlated unanimity.** Whenever `α ≤ β + m` for a natural number `m`
(for example `m = 1` whenever `α - β ≤ 1`, which can hold for judges whose mistakes are strongly correlated), the
unanimity false-to-true odds ratio of `k` judges is bounded below by
`∏ j < m, (β + j) / (β + k + j) ≥ (β / (β + k + m)) ^ m`. Adding more correlated judges reduces
Goodhart odds at most polynomially in `k`, never exponentially. -/
public theorem betaUnanimityOdds_ge_poly {α β : ℝ} (hβ : 0 < β) (hα : 0 < α) {m : ℕ}
    (hm : α ≤ β + m) (k : ℕ) :
    ∏ j ∈ Finset.range m, (β + j) / (β + k + j) ≤ betaUnanimityOdds α β k := by
  rw [betaUnanimityOdds_eq_prod hα hβ, ← prod_shift_eq hβ m k]
  refine Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => ?_)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- Special case `m = 1`: whenever `α ≤ β + 1`, the unanimity odds ratio of `k` correlated judges
is at least `β / (β + k)` (`1/k` decay instead of exponential). -/
public theorem betaUnanimityOdds_ge_inv_linear {α β : ℝ} (hβ : 0 < β) (hα : 0 < α)
    (hm : α ≤ β + 1) (k : ℕ) :
    β / (β + k) ≤ betaUnanimityOdds α β k := by
  simpa using betaUnanimityOdds_ge_poly hβ hα (m := 1) (by simpa using hm) k

/-! ## Judges who are wrong in different ways for right and for wrong answers -/

/-- **The chance that `k` judges all accept**, as a product. -/
public theorem betaUnanimityTPR_eq_prod {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    betaUnanimityTPR α β k = ∏ j ∈ Finset.range k, (α + j) / (α + β + j) := by
  have hb := (beta_pos hα hβ).ne'
  unfold betaUnanimityTPR
  rw [div_eq_iff hb]
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : Gamma (α + (k + 1 : ℕ)) = (α + k) * Gamma (α + k) := by
      rw [← Gamma_add_one (by positivity)]; congr 1; push_cast; ring
    have e2 : Gamma (α + (k + 1 : ℕ) + β) = (α + β + k) * Gamma (α + k + β) := by
      rw [show α + (k + 1 : ℕ) + β = (α + β + k) + 1 by push_cast; ring, Gamma_add_one (by positivity)]; congr 2; ring
    rw [Finset.prod_range_succ, mul_right_comm, ← ih]
    unfold beta
    rw [e1, e2]
    have : Gamma (α + k + β) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    field_simp

public theorem betaUnanimityTPR_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) : 0 < betaUnanimityTPR α β k := by
  rw [betaUnanimityTPR_eq_prod hα hβ]; exact Finset.prod_pos fun _ _ => by positivity

/-- **The chance that `k` judges all accept falls like `k ^ (-β)`.** Only `β` sets the speed, and not how often one judge accepts. -/
public theorem betaUnanimityTPR_tendsto {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ β * betaUnanimityTPR α β (k + 1)) atTop (𝓝 (Gamma (α + β) / Gamma α)) := by
  refine ((GammaSeq_tendsto_Gamma (α + β)).div (GammaSeq_tendsto_Gamma α) (Gamma_pos_of_pos hα).ne').congr'
    ((eventually_gt_atTop 0).mono fun k hk => ?_)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (0 : ℝ) < ∏ j ∈ Finset.range (k + 1), (α + j) := Finset.prod_pos fun _ _ => by positivity
  have h2 : (0 : ℝ) < ∏ j ∈ Finset.range (k + 1), (α + β + j) := Finset.prod_pos fun _ _ => by positivity
  have h3 : (0 : ℝ) < (k : ℝ) ^ α := rpow_pos_of_pos hk' _
  have h4 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  simp only [Pi.div_apply, GammaSeq]
  rw [betaUnanimityTPR_eq_prod hα hβ, Finset.prod_div_distrib, rpow_add hk']
  field_simp

/-- How often `k` judges all accept a wrong answer, divided by how often they all accept a right one. The chance that a judge accepts
differs from answer to answer: it has a Beta(`α`, `β`) distribution for right answers and a Beta(`α'`, `β'`) distribution for wrong
ones. -/
@[expose] public noncomputable def asymOdds (α β α' β' : ℝ) (k : ℕ) : ℝ := betaUnanimityTPR α' β' k / betaUnanimityTPR α β k

variable {α β α' β' P : ℝ}

public theorem asymOdds_pos (hα : 0 < α) (hβ : 0 < β) (hα' : 0 < α') (hβ' : 0 < β') (k : ℕ) : 0 < asymOdds α β α' β' k :=
  div_pos (betaUnanimityTPR_pos hα' hβ' k) (betaUnanimityTPR_pos hα hβ k)

private theorem asymOdds_succ (hα : 0 < α) (hβ : 0 < β) (hα' : 0 < α') (hβ' : 0 < β') (k : ℕ) :
    asymOdds α β α' β' (k + 1) = asymOdds α β α' β' k * (((α' + k) * (α + β + k)) / ((α' + β' + k) * (α + k))) := by
  unfold asymOdds
  rw [betaUnanimityTPR_eq_prod hα hβ, betaUnanimityTPR_eq_prod hα' hβ', betaUnanimityTPR_eq_prod hα hβ,
    betaUnanimityTPR_eq_prod hα' hβ', Finset.prod_range_succ, Finset.prod_range_succ]
  have h1 : (∏ j ∈ Finset.range k, (α + j) / (α + β + j)) ≠ 0 := (Finset.prod_pos fun _ _ => by positivity).ne'
  field_simp

/-- **When one more judge helps.** Asking judge `k + 1` as well lowers the odds of a wrong answer exactly if
`α' * β - α * β' < k * (β' - β)`. -/
public theorem asymOdds_succ_lt_iff (hα : 0 < α) (hβ : 0 < β) (hα' : 0 < α') (hβ' : 0 < β') (k : ℕ) :
    asymOdds α β α' β' (k + 1) < asymOdds α β α' β' k ↔ α' * β - α * β' < k * (β' - β) := by
  have h := asymOdds_pos hα hβ hα' hβ' k
  have e := asymOdds_succ hα hβ hα' hβ' k
  rw [e, mul_lt_iff_lt_one_right h, div_lt_one (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **The odds of a wrong answer go like `k ^ (β - β')`**, with the exact constant. -/
public theorem asymOdds_tendsto (hα : 0 < α) (hβ : 0 < β) (hα' : 0 < α') (hβ' : 0 < β') :
    Tendsto (fun k : ℕ => (k : ℝ) ^ (β' - β) * asymOdds α β α' β' (k + 1)) atTop
      (𝓝 ((Gamma (α' + β') / Gamma α') / (Gamma (α + β) / Gamma α))) := by
  have hc : Gamma (α + β) / Gamma α ≠ 0 := (div_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos hα)).ne'
  refine ((betaUnanimityTPR_tendsto hα' hβ').div (betaUnanimityTPR_tendsto hα hβ) hc).congr'
    ((eventually_gt_atTop 0).mono fun k hk => ?_)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have := (betaUnanimityTPR_pos hα hβ (k + 1)).ne'
  have := (rpow_pos_of_pos hk' β).ne'
  simp only [Pi.div_apply, asymOdds]
  rw [rpow_sub hk']
  field_simp

public theorem asymOdds_lt_succ_iff (hα : 0 < α) (hβ : 0 < β) (hα' : 0 < α') (hβ' : 0 < β') (k : ℕ) :
    asymOdds α β α' β' k < asymOdds α β α' β' (k + 1) ↔ k * (β' - β) < α' * β - α * β' := by
  have h := asymOdds_pos hα hβ hα' hβ' k
  have e := asymOdds_succ hα hβ hα' hβ' k
  rw [e, lt_mul_iff_one_lt_right h, one_lt_div (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **Rare wrong answers that nearly every judge accepts win in the end.** If `β' < β`, the odds of a wrong answer grow without limit,
however good each judge is on average. -/
public theorem asymOdds_atTop (hα : 0 < α) (hβ : 0 < β) (hα' : 0 < α') (hβ' : 0 < β') (h : β' < β) :
    Tendsto (asymOdds α β α' β') atTop atTop := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hc : 0 < (Gamma (α' + β') / Gamma α') / (Gamma (α + β) / Gamma α) :=
    div_pos (div_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos hα')) (div_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos hα))
  have hp : Tendsto (fun k : ℕ => (k : ℝ) ^ (β - β')) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 h)).comp tendsto_natCast_atTop_atTop
  refine (hp.atTop_mul_pos hc (asymOdds_tendsto hα hβ hα' hβ')).congr' ((eventually_gt_atTop 0).mono fun k hk => ?_)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← mul_assoc, ← rpow_add hk']; simp

/-- If `β < β'`, enough judges bring the odds of a wrong answer to zero. -/
public theorem asymOdds_zero (hα : 0 < α) (hβ : 0 < β) (hα' : 0 < α') (hβ' : 0 < β') (h : β < β') :
    Tendsto (asymOdds α β α' β') atTop (𝓝 0) := by
  have e : asymOdds α β α' β' = fun k => (asymOdds α' β' α β k)⁻¹ := by
    funext k; rw [asymOdds, asymOdds, inv_div]
  rw [e]
  exact (asymOdds_atTop hα' hβ' hα hβ h).inv_tendsto_atTop

/-- Precision from the odds of a wrong answer. -/
public theorem precision_eq_odds {t f : ℝ} (ht : 0 < t) : precision P t f = P / (P + (1 - P) * (f / t)) := by
  rw [precision, ← mul_div_mul_right P (P + (1 - P) * (f / t)) ht.ne']
  congr 1; field_simp

/-- **Too many judges.** If `β' < β`, then with unlimited draws an answer that all `k` judges accept is wrong almost surely once `k` is
large. -/
public theorem precision_unanimous_zero (hP : P < 1) (hα : 0 < α) (hβ : 0 < β) (hα' : 0 < α') (hβ' : 0 < β') (h : β' < β) :
    Tendsto (fun k => precision P (betaUnanimityTPR α β k) (betaUnanimityTPR α' β' k)) atTop (𝓝 0) := by
  have e k := precision_eq_odds (P := P) (f := betaUnanimityTPR α' β' k) (betaUnanimityTPR_pos hα hβ k)
  simp only [e]
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
    ((asymOdds_atTop hα hβ hα' hβ' h).const_mul_atTop (sub_pos.2 hP)))

/-- **More judges, always better in the end.** If `β < β'`, then with unlimited draws an answer that all `k` judges accept is right almost
surely once `k` is large. -/
public theorem precision_unanimous_one (hP : 0 < P) (hα : 0 < α) (hβ : 0 < β) (hα' : 0 < α') (hβ' : 0 < β') (h : β < β') :
    Tendsto (fun k => precision P (betaUnanimityTPR α β k) (betaUnanimityTPR α' β' k)) atTop (𝓝 1) := by
  have e k := precision_eq_odds (P := P) (f := betaUnanimityTPR α' β' k) (betaUnanimityTPR_pos hα hβ k)
  simp only [e]
  have := (tendsto_const_nhds (x := P)).div (tendsto_const_nhds.add ((asymOdds_zero hα hβ hα' hβ' h).const_mul (1 - P)))
    (by simpa using hP.ne')
  rw [mul_zero, add_zero, div_self hP.ne'] at this
  exact this

/-- **The best number of judges.** If `β' < β`, and `n` is the first number with `α * β' - α' * β ≤ n * (β - β')`, then no number of
judges is better than `n` for the precision of a unanimous yes. -/
public theorem precision_unanimous_le (hP0 : 0 < P) (hP1 : P < 1) (hα : 0 < α) (hβ : 0 < β) (hα' : 0 < α') (hβ' : 0 < β')
    (h : β' < β) (k : ℕ) :
    precision P (betaUnanimityTPR α β k) (betaUnanimityTPR α' β' k) ≤
      precision P (betaUnanimityTPR α β ⌈(α * β' - α' * β) / (β - β')⌉₊) (betaUnanimityTPR α' β' ⌈(α * β' - α' * β) / (β - β')⌉₊) := by
  set n := ⌈(α * β' - α' * β) / (β - β')⌉₊ with hn
  have hd : 0 < β - β' := sub_pos.2 h
  have down : ∀ j, j < n → asymOdds α β α' β' (j + 1) ≤ asymOdds α β α' β' j := fun j hj => by
    have := Nat.lt_ceil.1 hj
    rw [lt_div_iff₀ hd] at this
    exact ((asymOdds_succ_lt_iff hα hβ hα' hβ' j).2 (by linarith)).le
  have up : ∀ j, n ≤ j → asymOdds α β α' β' j ≤ asymOdds α β α' β' (j + 1) := fun j hj => by
    have := Nat.ceil_le.1 hj
    rw [div_le_iff₀ hd] at this
    exact not_lt.1 fun a => absurd ((asymOdds_succ_lt_iff hα hβ hα' hβ' j).1 a) (by linarith)
  have least : asymOdds α β α' β' n ≤ asymOdds α β α' β' k := by
    rcases le_total n k with hk | hk
    · exact Nat.le_induction le_rfl (fun j hj ih => ih.trans (up j hj)) k hk
    · exact Nat.decreasingInduction (motive := fun j _ => asymOdds α β α' β' n ≤ asymOdds α β α' β' j)
        (fun j hj ih => ih.trans (down j hj)) le_rfl hk
  rw [precision_eq_odds (betaUnanimityTPR_pos hα hβ k), precision_eq_odds (betaUnanimityTPR_pos hα hβ n)]
  have hq : 0 < 1 - P := sub_pos.2 hP1
  have hp := asymOdds_pos hα hβ hα' hβ' n
  exact div_le_div_of_nonneg_left hP0.le (add_pos hP0 (mul_pos hq hp)) (add_le_add_right (mul_le_mul_of_nonneg_left least hq.le) P)

/-- The chance that `k` judges all accept goes to zero. -/
public theorem betaUnanimityTPR_zero (hα : 0 < α) (hβ : 0 < β) : Tendsto (betaUnanimityTPR α β) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hp : Tendsto (fun k : ℕ => (k : ℝ) ^ (-β)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop
  have := hp.mul (betaUnanimityTPR_tendsto hα hβ)
  rw [zero_mul] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun k hk => ?_)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← mul_assoc, ← rpow_add hk']; simp

/-- **With a fixed number of draws, too many judges are useless and not harmful.** They accept none of the `N` answers, so the pick is
random and right as often as an answer is right, whatever the distributions. -/
public theorem acceptAcc_unanimous_base (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hα : 0 < α) (hβ : 0 < β) (hα' : 0 < α') (hβ' : 0 < β') (N : ℕ) :
    Tendsto (fun k => acceptAcc P (betaUnanimityTPR α β k) (betaUnanimityTPR α' β' k) N) atTop (𝓝 P) := by
  have ht := betaUnanimityTPR_zero hα hβ
  have hf := betaUnanimityTPR_zero hα' hβ'
  have ha : Tendsto (fun k => acceptRate P (betaUnanimityTPR α β k) (betaUnanimityTPR α' β' k)) atTop (𝓝 0) := by
    simpa [acceptRate] using (ht.const_mul P).add (hf.const_mul (1 - P))
  have h1 : Tendsto (fun k => 1 - (1 - acceptRate P (betaUnanimityTPR α β k) (betaUnanimityTPR α' β' k)) ^ N) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub ((tendsto_const_nhds (x := (1 : ℝ)).sub ha).pow N)
  have h2 : Tendsto (fun k => P * (1 - betaUnanimityTPR α β k) *
      (1 - acceptRate P (betaUnanimityTPR α β k) (betaUnanimityTPR α' β' k)) ^ (N - 1)) atTop (𝓝 P) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ)).sub ht).const_mul P).mul ((tendsto_const_nhds (x := (1 : ℝ)).sub ha).pow (N - 1))
  have h3 : Tendsto (fun k => precision P (betaUnanimityTPR α β k) (betaUnanimityTPR α' β' k) *
      (1 - (1 - acceptRate P (betaUnanimityTPR α β k) (betaUnanimityTPR α' β' k)) ^ N)) atTop (𝓝 0) := by
    refine bdd_le_mul_tendsto_zero' 1 (.of_forall fun k => ?_) h1
    have a := mul_nonneg hP0 (betaUnanimityTPR_pos hα hβ k).le
    have b := mul_nonneg (sub_nonneg.2 hP1) (betaUnanimityTPR_pos hα' hβ' k).le
    rw [precision, abs_of_nonneg (div_nonneg a (add_nonneg a b))]
    exact div_le_one_of_le₀ (by linarith) (add_nonneg a b)
  simpa [acceptAcc] using h3.add h2

/-! ## Permanent Goodhart ceiling from shared blind spots -/

/-- **Permanent Goodhart ceiling.** If a share `b > 0` of wrong answers fool every judge (so the
rule's false positive rate is at least `b`), and `t ≤ 1`, then Best-of-`N` precision can never
exceed `P / (P + (1 - P) * b)`, regardless of the number of judges. -/
public theorem shared_blindspot_precision_le {P t f b : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hb0 : 0 < b) (hbf : b ≤ f) :
    precision P t f ≤ P / (P + (1 - P) * b) := by
  unfold precision
  have hd1 : 0 < P * t + (1 - P) * f := by
    rcases eq_or_lt_of_le hP0 with rfl | hP0'
    · simp only [zero_mul, sub_zero, one_mul, zero_add]; linarith
    · nlinarith [mul_pos hP0' ht0, mul_nonneg (sub_nonneg.2 hP1) (hb0.le.trans hbf)]
  have hd2 : 0 < P + (1 - P) * b := by
    rcases eq_or_lt_of_le hP0 with rfl | hP0'
    · simpa using hb0
    · nlinarith [mul_nonneg (sub_nonneg.2 hP1) hb0.le]
  rw [div_le_div_iff₀ hd1 hd2]
  have h1 : P * (1 - P) * (t * b) ≤ P * (1 - P) * f := by
    have htb : t * b ≤ f := calc
      t * b ≤ 1 * b := mul_le_mul_of_nonneg_right ht1 hb0.le
      _ = b := one_mul b
      _ ≤ f := hbf
    exact mul_le_mul_of_nonneg_left htb (mul_nonneg hP0 (sub_nonneg.2 hP1))
  linarith

/-! ## Vote-count Best-of-`N` Goodhart collapse -/

/-- **Vote-count Goodhart collapse.** Score each draw by the number of approving judges `0, …, k`.
If the reliability `m j` (precision at `j` votes) rises up to an intermediate count `r < k` and
falls to a strictly lower precision at unanimous approval `m k < m r` (because shared blind spots
attract unanimous approval), then Best-of-`N` accuracy rises to a unique finite peak `N*` and
strictly collapses toward `m k` after it. -/
public theorem voteCount_exists_peak {k r : ℕ} {m F : ℕ → ℝ} (hF : IsLevelCDF k F)
    (hm : RisesThenFalls k r m) :
    ∃ n : ℕ, 1 ≤ n ∧
      (∀ N, 1 ≤ N → N < n → levelAcc k m F N < levelAcc k m F (N + 1)) ∧
      levelAcc k m F (n + 1) ≤ levelAcc k m F n ∧
      (∀ N, n < N → levelAcc k m F (N + 1) < levelAcc k m F N) ∧
      m k < levelAcc k m F n ∧
      ∀ N, 1 ≤ N → N ≠ n → N ≠ n + 1 → levelAcc k m F N < levelAcc k m F n :=
  levelAcc_exists_peak hF hm

end AISafetyAtlas.Goodhart.JudgePanel

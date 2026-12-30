module

public import AISafetyAtlas.Goodhart.JudgePanel

import Mathlib.Tactic.NormNum

/-!
# Best of `N` with a panel of judges, in numbers

Worked models witnessing the theorems of `AISafetyAtlas.Goodhart.JudgePanel`:

* `static_vs_bon_reversal` -- the exact `90%, 60%, 60%` independent panel where static accuracy
  (`Knowledge.UnequalJudges`) says to trust the first judge alone, yet under Best-of-`N` unanimous
  veto strictly beats the first judge alone (precision `95.3%` vs. `90%`).
* `correlated_veto_hurts` -- adding a correlated weaker judge that shares blind spots (`cPos = 0.7 <
  0.9 = cNeg`) strictly lowers Best-of-`N` accuracy even under unanimous veto.
* `beta_correlated_slowdown` -- in a high-correlation beta regime (`α = 0.34, β = 0.07`, near
  MiniMax-M2.7 on LLMBar), `k = 10` unanimous judges still have false-to-true odds above `0.0069`,
  versus `< 10⁻⁶` under independence.
* `shared_blindspot_cap` -- a `10%` shared blind spot caps Best-of-`N` precision at `10/11` at base
  rate `1/2`, regardless of panel size.
* `nine_judges_are_best` -- every judge accepts 90% of the right answers and 9% of the wrong ones, but a few wrong answers please nearly
  all judges. Nine judges are best, the next one hurts, and with more and more of them a unanimous yes is worth nothing.
* `every_judge_helps` -- the distributions fitted to nine language models on RAGTruth: there every added judge helps.
* `vote_count_goodhart_collapse` -- a 3-judge panel whose shared blind spot lowers reliability at
  unanimous approval (`3/3` votes) below `2/3` votes exhibits a strict Best-of-`N` peak and
  subsequent collapse.
-/

namespace AISafetyAtlas.Examples.Goodhart.JudgePanel

open Filter AISafetyAtlas.Goodhart.JudgePanel AISafetyAtlas.Goodhart.TestTimeScaling

/-- **Static vs. Best-of-`N` reversal.** For three independent judges at `90%, 60%, 60%` (where
static accuracy says to trust the first judge alone), requiring all three to agree strictly beats
the first judge alone for all sufficiently large `N` at base rate `1/2`. -/
public theorem static_vs_bon_reversal :
    ∀ᶠ N in atTop,
      acceptAcc (1 / 2) (9 / 10) (1 / 10) N <
        acceptAcc (1 / 2) ((9 / 10) * (6 / 10) * (6 / 10)) ((1 / 10) * (4 / 10) * (4 / 10)) N := by
  refine eventually_acceptAcc_lt (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) <;>
    (unfold acceptRate; norm_num)

/-- **Adding a correlated judge can strictly hurt even under unanimous veto.** Judge 1 has `80%`
accuracy (`t₁ = 0.8, f₁ = 0.2`), and conditioned on judge 1 accepting, judge 2 accepts right
answers with rate `0.7` and wrong answers with rate `0.9` (shared blind spots). Then `J₁ ∧ J₂`
is strictly worse than `J₁` alone for all sufficiently large `N`. -/
public theorem correlated_veto_hurts :
    ∀ᶠ N in atTop,
      acceptAcc (1 / 2) ((8 / 10) * (7 / 10)) ((2 / 10) * (9 / 10)) N <
        acceptAcc (1 / 2) (8 / 10) (2 / 10) N := by
  refine veto_correlated_hurts (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) <;>
    (unfold acceptRate; norm_num)

/-- **High-correlation slowdown (`α = 0.34, β = 0.07`, `k = 10`).** Under independence, 10 judges
at `34/41 ≈ 82.9%` accuracy give unanimity odds `(7/34)^10 < 1/1000000`. Under the beta hard-cases
model (`ρ ≈ 0.71`), unanimity odds are still at least `7/1007 > 1/150`. -/
public theorem beta_correlated_slowdown :
    ((7 / 100 : ℝ) / (34 / 100)) ^ 10 < 1 / 1000000 ∧
      (1 / 150 : ℝ) < betaUnanimityOdds (34 / 100) (7 / 100) 10 := by
  constructor
  · norm_num
  · have h := betaUnanimityOdds_ge_inv_linear (α := 34 / 100) (β := 7 / 100)
      (by norm_num) (by norm_num) (by norm_num) 10
    linarith [show (1 / 150 : ℝ) < (7 / 100) / (7 / 100 + (10 : ℕ)) by norm_num]

/-- **Permanent Goodhart ceiling from a 10% shared blind spot** at base rate `1/2`: no panel rule
with false positive rate at least `1/10` and `t ∈ (0, 1]` exceeds precision `10/11`. -/
public theorem shared_blindspot_cap {t f : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hf : 1 / 10 ≤ f) :
    precision (1 / 2) t f ≤ 10 / 11 := by
  have h := shared_blindspot_precision_le (P := 1 / 2) (b := 1 / 10)
    (by norm_num) (by norm_num) ht0 ht1 (by norm_num) hf
  linarith [show (1 / 2 : ℝ) / (1 / 2 + (1 - 1 / 2) * (1 / 10)) = 10 / 11 by norm_num]

/-- **Nine judges are best.** A judge accepts a right answer with a Beta(9, 1) chance, 90% on average, and a wrong one with a
Beta(1/20, 1/2) chance, 1/11 on average. The tenth judge already hurts, and with unlimited draws a unanimous yes from very many judges is
always wrong. With 20 draws the pick is then as good as a random one. -/
public theorem nine_judges_are_best :
    (∀ k, precision (1 / 2) (betaUnanimityTPR 9 1 k) (betaUnanimityTPR (1 / 20) (1 / 2) k) ≤
      precision (1 / 2) (betaUnanimityTPR 9 1 9) (betaUnanimityTPR (1 / 20) (1 / 2) 9)) ∧
    asymOdds 9 1 (1 / 20) (1 / 2) 9 < asymOdds 9 1 (1 / 20) (1 / 2) 10 ∧
    Tendsto (fun k => precision (1 / 2) (betaUnanimityTPR 9 1 k) (betaUnanimityTPR (1 / 20) (1 / 2) k)) atTop (nhds 0) ∧
    Tendsto (fun k => acceptAcc (1 / 2) (betaUnanimityTPR 9 1 k) (betaUnanimityTPR (1 / 20) (1 / 2) k) 20) atTop (nhds (1 / 2)) := by
  have hn : ⌈((9 : ℝ) * (1 / 2) - 1 / 20 * 1) / (1 - 1 / 2)⌉₊ = 9 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  refine ⟨fun k => ?_, ?_, ?_, ?_⟩
  · have h := precision_unanimous_le (P := 1 / 2) (α := 9) (β := 1) (α' := 1 / 20) (β' := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
    rwa [hn] at h
  · exact (asymOdds_lt_succ_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) 9).2 (by norm_num)
  · exact precision_unanimous_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact acceptAcc_unanimous_base (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 20

/-- **Every judge helps** with the distributions fitted to nine language models that check 914 answers of RAGTruth. -/
public theorem every_judge_helps :
    (∀ k, asymOdds (218 / 100) (49 / 100) (55 / 100) (147 / 100) (k + 1) < asymOdds (218 / 100) (49 / 100) (55 / 100) (147 / 100) k) ∧
    Tendsto (fun k => precision (56 / 100) (betaUnanimityTPR (218 / 100) (49 / 100) k) (betaUnanimityTPR (55 / 100) (147 / 100) k)) atTop
      (nhds 1) := by
  refine ⟨fun k => (asymOdds_succ_lt_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) k).2 ?_,
    precision_unanimous_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  nlinarith

/-- Reliability by vote count (`0, 1, 2, 3`) for a 3-judge panel with a shared blind spot at
unanimity (`3/3` votes is less reliable than `2/3` votes). -/
@[expose] public noncomputable def blindspotReliability : ℕ → ℝ
  | 0 => 1 / 10
  | 1 => 4 / 10
  | 2 => 9 / 10
  | _ => 5 / 10

/-- Score CDF by vote count (`0, 1, 2, 3`) for the 3-judge blind-spot panel. -/
@[expose] public noncomputable def blindspotCDF : ℕ → ℝ
  | 0 => 0
  | 1 => 25 / 100
  | 2 => 55 / 100
  | 3 => 85 / 100
  | _ => 1

/-- **Vote-count Goodhart collapse.** Best-of-`N` by vote count on the 3-judge blind-spot panel
strictly rises to a finite peak above `0.50` and strictly falls toward `0.50` thereafter. -/
public theorem vote_count_goodhart_collapse :
    ∃ n : ℕ, 1 ≤ n ∧
      (∀ N, 1 ≤ N → N < n →
        levelAcc 3 blindspotReliability blindspotCDF N <
          levelAcc 3 blindspotReliability blindspotCDF (N + 1)) ∧
      levelAcc 3 blindspotReliability blindspotCDF (n + 1) ≤
        levelAcc 3 blindspotReliability blindspotCDF n ∧
      (∀ N, n < N →
        levelAcc 3 blindspotReliability blindspotCDF (N + 1) <
          levelAcc 3 blindspotReliability blindspotCDF N) ∧
      blindspotReliability 3 < levelAcc 3 blindspotReliability blindspotCDF n ∧
      ∀ N, 1 ≤ N → N ≠ n → N ≠ n + 1 →
        levelAcc 3 blindspotReliability blindspotCDF N <
          levelAcc 3 blindspotReliability blindspotCDF n := by
  refine voteCount_exists_peak (r := 2) ?_ ?_
  · refine ⟨rfl, rfl, fun j hj => ?_⟩
    interval_cases j <;> simp [blindspotCDF] <;> norm_num
  · refine ⟨by omega, fun j hj => ?_, fun j hj₁ hj₂ => ?_, ?_⟩
    · interval_cases j
      · simp [blindspotReliability]; norm_num
      · simp [blindspotReliability]; norm_num
    · interval_cases j; simp [blindspotReliability]; norm_num
    · simp [blindspotReliability]; norm_num

/-- **Additional worked witnesses** for monotonicity, base-rate recovery at `N = 1`, independent
veto improvement, strict correlation inflation at `k = 2`, and the `HardCases.betaMeasure`
integral forms. -/
public theorem single_judge_monotone_and_base :
    acceptAcc (1 / 2) (9 / 10) (1 / 10) 1 = 1 / 2 ∧
      acceptAcc (1 / 2) (9 / 10) (1 / 10) 1 ≤ acceptAcc (1 / 2) (9 / 10) (1 / 10) 2 := by
  refine ⟨acceptAcc_one (by unfold acceptRate; norm_num),
    acceptAcc_mono (by norm_num) (by norm_num) (by unfold acceptRate; norm_num)
      (by unfold acceptRate; norm_num) (by norm_num) le_rfl⟩

public theorem independent_weak_judge_improves_veto :
    precision (1 / 2) (9 / 10) (1 / 10) <
      precision (1 / 2) ((9 / 10) * (6 / 10)) ((1 / 10) * (4 / 10)) :=
  veto_independent_improves (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

public theorem beta_two_judges_strictly_worse_than_independent :
    ((7 / 100 : ℝ) / (34 / 100)) ^ 2 < betaUnanimityOdds (34 / 100) (7 / 100) 2 :=
  indep_odds_lt_betaUnanimityOdds (by norm_num) (by norm_num) le_rfl

public theorem beta_moments_witness :
    ENNReal.ofReal (betaUnanimityTPR (34 / 100) (7 / 100) 2) =
        ∫⁻ θ, AISafetyAtlas.Knowledge.HardCases.judgment θ true ^ 2
          ∂ProbabilityTheory.betaMeasure (34 / 100) (7 / 100) ∧
      ENNReal.ofReal (betaUnanimityFPR (34 / 100) (7 / 100) 2) =
        ∫⁻ θ, AISafetyAtlas.Knowledge.HardCases.judgment θ false ^ 2
          ∂ProbabilityTheory.betaMeasure (34 / 100) (7 / 100) :=
  ⟨betaUnanimityTPR_eq_lintegral (by norm_num) (by norm_num) 2,
    betaUnanimityFPR_eq_lintegral (by norm_num) (by norm_num) 2⟩

end AISafetyAtlas.Examples.Goodhart.JudgePanel

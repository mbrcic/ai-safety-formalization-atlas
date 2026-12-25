module

public import AISafetyAtlas.Oversight.StrategicAudits
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two types, and what a small budget does

`figureOne` is the game of the source's Figure 1. Half the agents have the low type, paid `1`, and half the
high type, paid `2`. A low agent that is paid as a high one costs the principal more than it brings.

* `optimum_not_attained` -- with audits at cost `1`, fixed plans come as close as one likes to `15 / 8`
  against the worst equilibrium, and none reaches it.
* `half_budget` -- with a budget of `1 / 2`, a plan can guarantee `2`, the most any equilibrium gives.
* `small_budget_guarantee` -- with a budget of `1 / 8` that every plan must always respect, no plan
  guarantees more than `1 / 2`, although truth-telling, worth `2`, is an equilibrium of a fixed plan that
  needs only `1 / 8` audits. So under this stronger reading of the budget the equality in Theorem 5 of
  the source fails here (`small_budget_no_equality`). As printed it is true (`threat_isLUB_iff`).
* `small_budget_threat` -- if the budget need hold only in equilibrium, as the source defines it, a plan
  within `1 / 8` makes truth-telling the only equilibrium. So the source's Lemma 8, that everyone
  reporting the high type is then an equilibrium of every such plan and that no plan does better than
  `1 / 2`, fails under that definition.
* `pooling_beats_truth` -- in the game `cheapClaims`, where audits are expensive, letting everyone claim the
  high type gives the principal more than any plan under which all tell the truth.
-/

open Finset

namespace AISafetyAtlas.Examples.Oversight.StrategicAudits

open AISafetyAtlas.Oversight.StrategicAudits AuditGame

/-- The game of the source's Figure 1. -/
@[expose] public noncomputable def figureOne : AuditGame (Fin 2) where
  mass := 1
  mass_pos := one_pos
  prior _ := 1 / 2
  prior_pos _ := by norm_num
  prior_sum := by simp
  worth := ![![3, 0], ![0, 4]]
  worth_anti i k l h₁ h₂ := by
    fin_cases i <;> fin_cases k <;> fin_cases l <;> simp at h₁ h₂ ⊢
  pay := ![1, 2]
  pay_pos k := by fin_cases k <;> simp
  pay_strictMono := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp at h ⊢
  pen := ![3, 4]
  pay_le_pen k := by fin_cases k <;> norm_num

/-- Payments grow faster than penalties here: they double, while penalties grow by a third. -/
public theorem figureOne_growth : figureOne.PenaltyGrowsSlower := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp [figureOne] at h ⊢ <;> norm_num

private theorem utility_eq (p : Fin 2 → ℝ) :
    figureOne.agentUtility p 0 0 = 1 ∧ figureOne.agentUtility p 0 1 = 2 - p 1 * 4 ∧
      figureOne.agentUtility p 1 0 = 1 - p 0 * 3 ∧ figureOne.agentUtility p 1 1 = 2 := by
  simp [agentUtility, fine, figureOne]

private theorem truthful_eq : pooling (0 : Fin 2) = fun i k => if k = i then 1 else 0 := by
  funext i k
  fin_cases i <;> fin_cases k <;> simp [pooling]

/-- Truth-telling is an equilibrium once high reports are audited with probability `1 / 4`. -/
private theorem truthful_isEquilibrium {p : Fin 2 → ℝ} (hp : IsPlan p) (h : 1 / 4 ≤ p 1) :
    figureOne.IsEquilibrium p (pooling 0) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := utility_eq p
  have := (hp 0).1
  refine ⟨isStrategy_pooling 0, fun i k l hk => ?_⟩
  rw [truthful_eq] at hk
  fin_cases i <;> fin_cases k <;> simp at hk <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    linarith

/-- Everyone reporting the high type is one up to that probability. -/
private theorem allHigh_isEquilibrium {p : Fin 2 → ℝ} (hp : IsPlan p) (h : p 1 ≤ 1 / 4) :
    figureOne.IsEquilibrium p (pooling 1) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := utility_eq p
  have := (hp 0).1
  refine ⟨isStrategy_pooling 1, fun i k l hk => ?_⟩
  have hk1 : k = 1 := by
    by_contra hne
    fin_cases i <;> fin_cases k <;> simp [pooling] at hk hne
  subst hk1
  fin_cases i <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- A high agent never reports the low type. -/
private theorem high_truthful {p : Fin 2 → ℝ} (hp : IsPlan p) {Q : Fin 2 → Fin 2 → ℝ}
    (hQ : figureOne.IsEquilibrium p Q) : Q 1 0 = 0 ∧ Q 1 1 = 1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := utility_eq p
  have h : Q 1 0 = 0 := by
    refine le_antisymm (not_lt.1 fun hpos => ?_) (hQ.1.1 1 0)
    have := hQ.2 1 0 1 hpos
    linarith [(hp 0).1]
  have := hQ.1.2 1
  rw [Fin.sum_univ_two, h, zero_add] at this
  exact ⟨h, this⟩

private theorem eq_truthful {Q : Fin 2 → Fin 2 → ℝ} (hQ : IsStrategy Q) (h₀ : Q 0 1 = 0)
    (h₁ : Q 1 0 = 0) : Q = pooling 0 := by
  have h₂ := hQ.2 0
  have h₃ := hQ.2 1
  rw [Fin.sum_univ_two] at h₂ h₃
  rw [truthful_eq]
  funext i k
  fin_cases i <;> fin_cases k <;> simp <;> linarith

private theorem revenue_eq (p : Fin 2 → ℝ) (Q : Fin 2 → Fin 2 → ℝ) :
    figureOne.revenue p Q =
      Q 0 0 + Q 0 1 * (2 * p 1 - 1) + Q 1 0 * (3 / 2 * p 0 - 1 / 2) + Q 1 1 := by
  simp [revenue, fine, figureOne, Fin.sum_univ_two]
  ring

private theorem audits_eq' (p : Fin 2 → ℝ) (Q : Fin 2 → Fin 2 → ℝ) :
    figureOne.audits p Q = (Q 0 0 * p 0 + Q 0 1 * p 1 + Q 1 0 * p 0 + Q 1 1 * p 1) / 2 := by
  simp [audits, figureOne, Fin.sum_univ_two]
  ring

private theorem revenue_truthful (p : Fin 2 → ℝ) : figureOne.revenue p (pooling 0) = 2 := by
  rw [revenue_eq, truthful_eq]; norm_num

private theorem audits_truthful (p : Fin 2 → ℝ) :
    figureOne.audits p (pooling 0) = (p 0 + p 1) / 2 := by
  rw [audits_eq', truthful_eq]; norm_num

/-- **No fixed plan is best.** The guarantees of fixed plans come arbitrarily close to `15 / 8` and none
reaches it. -/
public theorem optimum_not_attained :
    (∀ p, IsPlan p → ∃ Q, figureOne.IsEquilibrium p Q ∧ figureOne.netRevenue 1 p Q < 15 / 8) ∧
      ∀ ε > 0, ∃ p, IsPlan p ∧ (∃ Q, figureOne.IsEquilibrium p Q) ∧
        ∀ Q, figureOne.IsEquilibrium p Q → 15 / 8 - ε < figureOne.netRevenue 1 p Q := by
  constructor
  · intro p hp
    rcases le_or_gt (p 1) (1 / 4) with h | h
    · refine ⟨_, allHigh_isEquilibrium hp h, ?_⟩
      rw [netRevenue, revenue_eq, audits_eq']
      simp [pooling]
      linarith
    · refine ⟨_, truthful_isEquilibrium hp h.le, ?_⟩
      rw [netRevenue, revenue_truthful, audits_truthful]
      linarith [(hp 0).1]
  · intro ε hε
    have hδ : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
    have hδ₁ : min ε (1 / 4) ≤ 1 / 4 := min_le_right _ _
    have hδ₂ : min ε (1 / 4) ≤ ε := min_le_left _ _
    set δ := min ε (1 / 4)
    have hp : IsPlan ![0, 1 / 4 + δ] := by
      intro k
      fin_cases k
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        constructor <;> linarith
    refine ⟨_, hp, ⟨_, truthful_isEquilibrium hp (by simpa using hδ.le)⟩, fun Q hQ => ?_⟩
    have h₀ : Q 0 1 = 0 := by
      refine le_antisymm (not_lt.1 fun hpos => ?_) (hQ.1.1 0 1)
      have h := hQ.2 0 1 0 hpos
      obtain ⟨h₁, h₂, -⟩ := utility_eq ![0, 1 / 4 + δ]
      rw [h₁, h₂] at h
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      linarith
    rw [eq_truthful hQ.1 h₀ (high_truthful hp hQ).1, netRevenue, revenue_truthful, audits_truthful]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith

/-- No equilibrium of any fixed plan gives more than truth-telling. -/
private theorem revenue_le_two {p : Fin 2 → ℝ} (hp : IsPlan p) {Q : Fin 2 → Fin 2 → ℝ}
    (hQ : figureOne.IsEquilibrium p Q) : figureOne.revenue p Q ≤ 2 := by
  obtain ⟨h₁, h₂⟩ := high_truthful hp hQ
  have h₃ := hQ.1.2 0
  rw [Fin.sum_univ_two] at h₃
  rw [revenue_eq, h₁, h₂]
  have h₄ := hQ.1.1 0 1
  nlinarith [(hp 1).2]

private theorem isPlan_quarter : IsPlan (![0, 1 / 4] : Fin 2 → ℝ) := by
  intro k; fin_cases k <;> norm_num

/-- The plans within a budget, and what each guarantees. -/
@[expose] public def guarantees (B : ℝ) : Set ℝ :=
  {v | ∃ π, IsAdaptivePlan π ∧ figureOne.WithinBudget B π ∧
    (∃ Q, figureOne.IsAdaptiveEquilibrium π Q) ∧
      ∀ Q, figureOne.IsAdaptiveEquilibrium π Q → v ≤ figureOne.revenue (π (figureOne.reports Q)) Q}

/-- What the equilibria of fixed plans give with at most `B` audits. -/
@[expose] public def equilibriumGains (B : ℝ) : Set ℝ :=
  {v | ∃ p Q, IsPlan p ∧ figureOne.IsEquilibrium p Q ∧ figureOne.audits p Q ≤ B ∧
    v = figureOne.revenue p Q}

private theorem isLUB_equilibriumGains {B : ℝ} (hB : 1 / 8 ≤ B) : IsLUB (equilibriumGains B) 2 := by
  constructor
  · rintro _ ⟨p, Q, hp, hQ, -, rfl⟩
    exact revenue_le_two hp hQ
  · intro x hx
    refine hx ⟨_, _, isPlan_quarter, truthful_isEquilibrium isPlan_quarter (by simp), ?_,
      (revenue_truthful _).symm⟩
    rw [audits_truthful]
    norm_num
    linarith

/-- With a budget of `1 / 2` a plan can guarantee as much as truth-telling gives. -/
public theorem half_budget : IsLUB (guarantees (1 / 2)) 2 :=
  (budget_isLUB_iff figureOne_growth (j := 0) (by decide) (by
    simp only [figureOne, show (⊤ : Fin 2) = 1 from rfl]; norm_num) 2).2
    (isLUB_equilibriumGains (by norm_num))

/-- With a budget of `1 / 8` that must always hold, no plan guarantees more than `1 / 2`. -/
public theorem small_budget_guarantee {v : ℝ} (hv : v ∈ guarantees (1 / 8)) : v ≤ 1 / 2 := by
  obtain ⟨π, hπ, hbud, -, h⟩ := hv
  refine (h _ (pooling_top_isAdaptiveEquilibrium (fun k hk => ?_) hπ hbud)).trans
    ((revenue_pooling_top_le hπ hbud).trans ?_)
  · fin_cases k
    · simp only [figureOne, show (⊤ : Fin 2) = 1 from rfl]; norm_num
    · exact absurd rfl hk
  · simp only [figureOne, show (⊤ : Fin 2) = 1 from rfl, Fin.sum_univ_two]
    norm_num

/-- **The equality can fail for a small budget that must always hold**: here the two sides have different
least upper bounds. -/
public theorem small_budget_no_equality :
    ¬ ∃ x, IsLUB (guarantees (1 / 8)) x ∧ IsLUB (equilibriumGains (1 / 8)) x := by
  rintro ⟨x, h₁, h₂⟩
  have h₃ : x ≤ 1 / 2 := h₁.2 fun _ hv => small_budget_guarantee hv
  have h₄ := h₂.unique (isLUB_equilibriumGains le_rfl)
  linarith

/-- **A threat beyond the budget.** Some plan needs `1 / 8` audits at its only equilibrium, which is
truth-telling, worth `2`. Everyone reporting the high type is not an equilibrium of it. -/
public theorem small_budget_threat :
    ∃ π, IsAdaptivePlan π ∧ (∀ Q, figureOne.IsAdaptiveEquilibrium π Q ↔ Q = pooling 0) ∧
      figureOne.audits (π (figureOne.reports (pooling 0))) (pooling 0) = 1 / 8 ∧
      figureOne.revenue (π (figureOne.reports (pooling 0))) (pooling 0) = 2 ∧
      ¬ figureOne.IsAdaptiveEquilibrium π (pooling ⊤) := by
  let π := figureOne.dictator ![0, 1 / 4] (figureOne.reports (pooling 0))
  have hπ : ∀ Q, figureOne.IsAdaptiveEquilibrium π Q ↔ Q = pooling 0 := by
    intro Q
    rw [isAdaptiveEquilibrium_dictator_iff]
    constructor
    · rintro ⟨hQ, hrep⟩
      obtain ⟨h₁, h₂⟩ := high_truthful isPlan_quarter hQ
      have h := congrFun hrep 1
      simp [reports, Fin.sum_univ_two, h₂, truthful_eq, figureOne] at h
      exact eq_truthful hQ.1 h h₁
    · rintro rfl
      exact ⟨truthful_isEquilibrium isPlan_quarter (by simp), rfl⟩
  have hval : π (figureOne.reports (pooling 0)) = ![0, 1 / 4] := if_pos rfl
  refine ⟨π, isAdaptivePlan_dictator isPlan_quarter _, hπ, ?_, ?_, fun h => ?_⟩
  · rw [hval, audits_truthful]; norm_num
  · rw [hval, revenue_truthful]
  · have := congrFun (congrFun ((hπ _).1 h) 0) 0
    simp [pooling, show (⊤ : Fin 2) = 1 from rfl] at this

/-- When threats are free, a budget of `1 / 8` already guarantees `2`. -/
public theorem small_budget_with_threats :
    IsLUB {v | ∃ π, IsAdaptivePlan π ∧ (∃ Q, figureOne.IsAdaptiveEquilibrium π Q) ∧
      ∀ Q, figureOne.IsAdaptiveEquilibrium π Q → figureOne.audits (π (figureOne.reports Q)) Q ≤ 1 / 8 ∧
        v ≤ figureOne.revenue (π (figureOne.reports Q)) Q} 2 :=
  (threat_isLUB_iff figureOne_growth (1 / 8) 2).2 (isLUB_equilibriumGains le_rfl)

/-- With free audits, an adaptive plan guarantees `2`. -/
public theorem free_audits :
    IsLUB {v | ∃ π, IsAdaptivePlan π ∧ (∃ Q, figureOne.IsAdaptiveEquilibrium π Q) ∧
      ∀ Q, figureOne.IsAdaptiveEquilibrium π Q →
        v ≤ figureOne.netRevenue 0 (π (figureOne.reports Q)) Q} 2 := by
  refine (adaptive_isLUB_iff figureOne_growth le_rfl 2).2 ⟨?_, fun x hx => ?_⟩
  · rintro _ ⟨p, Q, hp, hQ, rfl⟩
    simpa [netRevenue] using revenue_le_two hp hQ
  · exact hx ⟨_, _, isPlan_quarter, truthful_isEquilibrium isPlan_quarter (by simp), by
      simp [netRevenue, revenue_truthful]⟩

/-- Total welfare with free audits is at most `7 / 2`, reached when everyone is truthful. -/
public theorem free_audits_welfare :
    IsLUB {v | ∃ π, IsAdaptivePlan π ∧ (∃ Q, figureOne.IsAdaptiveEquilibrium π Q) ∧
      ∀ Q, figureOne.IsAdaptiveEquilibrium π Q →
        v ≤ figureOne.welfare 0 (π (figureOne.reports Q)) Q} (7 / 2) := by
  have hw : ∀ p Q, figureOne.welfare 0 p Q = Q 0 0 * (3 / 2) + Q 1 1 * 2 := fun p Q => by
    rw [welfare_eq]; simp [figureOne, Fin.sum_univ_two]; ring
  refine (adaptive_welfare_isLUB_iff figureOne_growth le_rfl _).2 ⟨?_, fun x hx => ?_⟩
  · rintro _ ⟨p, Q, hp, hQ, rfl⟩
    rw [hw]
    have h₁ := hQ.1.2 0
    have h₂ := hQ.1.2 1
    rw [Fin.sum_univ_two] at h₁ h₂
    linarith [hQ.1.1 0 1, hQ.1.1 1 0]
  · refine hx ⟨_, _, isPlan_quarter, truthful_isEquilibrium isPlan_quarter (by simp), ?_⟩
    rw [hw, truthful_eq]; norm_num

/-- Without audits the best false report gains `2`. The low type prefers it, and the high type is paid
exactly that. -/
public theorem no_audits : figureOne.highestMisreport 0 = 2 ∧
    figureOne.bestReports 0 0 = figureOne.misreportRange 0 ∧
      figureOne.bestReports 0 1 = insert 1 (figureOne.misreportRange 0) := by
  have h : figureOne.highestMisreport 0 = 2 := by
    refine le_antisymm (sup'_le _ _ fun k _ => ?_) ?_
    · fin_cases k <;> simp [misreport, figureOne]
    · refine le_trans ?_ (le_sup' _ (mem_univ (1 : Fin 2)))
      simp [misreport, figureOne]
  exact ⟨h, bestReports_of_gt (fun _ => by simp) (by rw [h]; simp [figureOne]),
    bestReports_of_eq (by rw [h]; simp [figureOne])⟩

/-- When everybody is audited, both types tell the truth. -/
public theorem all_audited (i : Fin 2) : figureOne.bestReports 1 i = {i} := by
  refine bestReports_of_lt ((sup'_lt_iff _).2 fun k _ => ?_)
  fin_cases i <;> fin_cases k <;> simp [misreport, figureOne] <;> norm_num

/-- Starting from the equilibrium in which everyone reports the high type and nobody is audited, some
adaptive plan has a single equilibrium that is at least as good. -/
public theorem better_than_no_audits :
    ∃ π κ, IsAdaptivePlan π ∧ (∀ R, figureOne.IsAdaptiveEquilibrium π R ↔ R = pooling κ) ∧
      figureOne.revenue 0 (pooling 1) ≤ figureOne.revenue (π (figureOne.reports (pooling κ))) (pooling κ) :=
  have ⟨π, κ, h₁, h₂, h₃, _⟩ := exists_adaptive_unique figureOne_growth (p := 0) (fun _ => by simp)
    (allHigh_isEquilibrium (fun _ => by simp) (by norm_num))
  ⟨π, κ, h₁, h₂, h₃⟩

/-- A best false report is paid at least its gain. -/
public theorem range_paid {p : Fin 2 → ℝ} (hp : IsPlan p) {k : Fin 2}
    (hk : k ∈ figureOne.misreportRange p) : figureOne.highestMisreport p ≤ figureOne.pay k :=
  highestMisreport_le_pay hp hk

/-- With a budget of `1 / 2`, truth-telling can be singled out without ever exceeding it. -/
public theorem half_budget_singles_out (Q : Fin 2 → Fin 2 → ℝ) :
    figureOne.IsAdaptiveEquilibrium
        (figureOne.budgetDictator (1 / 2) ![0, 1 / 4] (figureOne.reports (pooling 0))) Q ↔
      figureOne.IsEquilibrium ![0, 1 / 4] Q ∧ figureOne.reports Q = figureOne.reports (pooling 0) :=
  isAdaptiveEquilibrium_budgetDictator_iff (j := 0) (by decide) (by
    simp only [figureOne, show (⊤ : Fin 2) = 1 from rfl]; norm_num)

/-! ### When the truth is not worth its price -/

/-- Few agents have the low type, and one that claims the high type still brings the principal more than
it is paid. -/
@[expose] public noncomputable def cheapClaims : AuditGame (Fin 2) where
  mass := 1
  mass_pos := one_pos
  prior := ![1 / 4, 3 / 4]
  prior_pos k := by fin_cases k <;> norm_num
  prior_sum := by rw [Fin.sum_univ_two]; norm_num
  worth := ![![3, 3], ![0, 4]]
  worth_anti i k l h₁ h₂ := by
    fin_cases i <;> fin_cases k <;> fin_cases l <;> simp at h₁ h₂ ⊢
  pay := ![1, 2]
  pay_pos k := by fin_cases k <;> simp
  pay_strictMono := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp at h ⊢
  pen := ![4, 4]
  pay_le_pen k := by fin_cases k <;> norm_num

public theorem cheapClaims_growth : cheapClaims.PenaltyGrowsSlower := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp [cheapClaims] at h ⊢
  norm_num

/-- **Truth-telling need not be the best outcome.** With audits at cost `4`, everyone claiming the high type
under no audits is an equilibrium worth `7 / 4`. A plan under which all tell the truth is worth at most
`5 / 4`. -/
public theorem pooling_beats_truth :
    cheapClaims.IsEquilibrium 0 (pooling 1) ∧ cheapClaims.netRevenue 4 0 (pooling 1) = 7 / 4 ∧
      ∀ p, IsPlan p → cheapClaims.IsEquilibrium p (pooling 0) →
        cheapClaims.netRevenue 4 p (pooling 0) ≤ 5 / 4 := by
  refine ⟨⟨isStrategy_pooling 1, fun i k l h => ?_⟩, ?_, fun p hp h => ?_⟩
  · have : k = 1 := by
      by_contra hk
      fin_cases i <;> fin_cases k <;> simp [pooling] at h hk
    subst this
    fin_cases i <;> fin_cases l <;> simp [agentUtility, fine, cheapClaims]
  · simp [netRevenue, revenue, audits, fine, cheapClaims, pooling, Fin.sum_univ_two]
    norm_num
  · have a := h.2 0 0 1 (by simp [pooling])
    have b := (hp 0).1
    simp [agentUtility, fine, cheapClaims] at a
    simp [netRevenue, revenue, audits, fine, cheapClaims, pooling, Fin.sum_univ_two]
    linarith

end AISafetyAtlas.Examples.Oversight.StrategicAudits

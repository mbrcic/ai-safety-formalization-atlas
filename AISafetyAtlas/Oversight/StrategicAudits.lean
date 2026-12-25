module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auditing agents that misreport when it pays

Each agent has a private type and reports a type, truthfully or not. Higher reports pay more. A report of
type `k` is audited with probability `p k`, and a false one that is caught costs `pen k`. The agents see
the audit plan and settle in an equilibrium, and the principal gets the worst one.

* `bestReports_of_lt`, `bestReports_of_gt`, `bestReports_of_eq` -- whatever the plan, there is one level
  `highestMisreport p` that decides everything: types paid more tell the truth, types paid less all send
  one of the reports with the best misreport.
* `exists_adaptive_unique` -- a plan that reacts to the distribution of reports can bring about, as the
  *only* equilibrium, an outcome at least as good as any equilibrium of any fixed plan, with no more audits.
  In it every type below some type `κ` reports `κ`, and all others are truthful (`pooling κ`).
* `adaptive_isLUB_iff` -- so against the worst equilibrium an adaptive plan guarantees as much as the
  best equilibrium of the best fixed plan gives. `adaptive_welfare_isLUB_iff` is the same for total
  welfare.
* `budget_isLUB_iff` -- the same holds under a budget of `B` audits that the plan must respect for every
  distribution of reports, provided `B` is large enough to make the highest report unattractive when
  everyone sends it.
* `pooling_top_isAdaptiveEquilibrium` -- with a smaller budget, "everyone reports the highest type" is
  an equilibrium of every such plan, and `revenue_pooling_top_le` bounds what the principal then gets.
* `threat_isLUB_iff` -- if the budget has to be respected only in equilibrium, so that a plan may threaten
  more audits than it can pay for, the equality holds for every budget.

## Two readings of the budget

The source defines a budgeted plan as one that stays within `B` at each of its equilibria. Its Lemma 8,
about small budgets, needs the budget to hold for every distribution of reports, and is false under the
printed definition. Under the stronger reading that lemma is true, but the equality of its Theorem 5 can
fail when the budget is no larger than the lemma's threshold. Both counterexamples are in
`AISafetyAtlas.Examples.Oversight.StrategicAudits`, on the game of the source's Figure 1. The two budget theorems here are what holds under each reading.

## Scope

There are finitely many ordered types, each with positive probability, and a continuum of agents, so one
agent does not move the distribution of reports. Misreporting higher never helps the principal, penalties
are at least as large as payments, and the main results assume that payments grow at least as fast as
penalties, in proportion (`PenaltyGrowsSlower`). An audit finds out only whether the report was false. The
approximation algorithm of the source and its learning result are not here.

## Provenance

S. Das, F.-Y. Yu and Y. Zhang, *Optimally Auditing Adversarial Agents*, AAAI 2026, 16787-16794,
doi:10.1609/aaai.v40i20.38722: the model, Lemmas 1 and 6, Theorem 4 and Remark 1. Lemma 7,
which keeps the audit plan fixed, is not here; `exists_adaptive_unique` takes its place. The budgeted setting
(Lemmas 8 to 10 and Theorem 5) is only in the full version, arXiv:2604.25085v1. The outcome in
`exists_adaptive_unique` differs from the source's: misreporting types pool at the lowest truthful type.
That makes the equilibrium unique without the source's `ε` of slack.
-/

open Finset

namespace AISafetyAtlas.Oversight.StrategicAudits

/-- An audit game: the mass of agents, how likely each type is, what a report is worth to the principal,
what it pays, and the penalty for a false report that is caught. -/
public structure AuditGame (T : Type*) [Fintype T] [LinearOrder T] where
  /-- The total mass of agents. -/
  mass : ℝ
  mass_pos : 0 < mass
  /-- The probability of each type. -/
  prior : T → ℝ
  prior_pos : ∀ i, 0 < prior i
  prior_sum : ∑ i, prior i = 1
  /-- What the principal receives from an agent of type `i` that reports `k`. -/
  worth : T → T → ℝ
  /-- Reporting further above the true type never helps the principal. -/
  worth_anti : ∀ i k l, i ≤ k → k ≤ l → worth i l ≤ worth i k
  /-- What a report pays. -/
  pay : T → ℝ
  pay_pos : ∀ k, 0 < pay k
  pay_strictMono : StrictMono pay
  /-- What a false report costs when audited. -/
  pen : T → ℝ
  pay_le_pen : ∀ k, pay k ≤ pen k

/-- `p k` is a probability for every report `k`. -/
@[expose] public def IsPlan {T : Type*} (p : T → ℝ) : Prop := ∀ k, 0 ≤ p k ∧ p k ≤ 1

variable {T : Type*} [Fintype T] [LinearOrder T]

/-- `Q i k` is the share of type `i` that reports `k`. -/
@[expose] public def IsStrategy (Q : T → T → ℝ) : Prop :=
  (∀ i k, 0 ≤ Q i k) ∧ ∀ i, ∑ k, Q i k = 1

/-- Every type below `κ` reports `κ`, and every other type is truthful. -/
@[expose] public def pooling (κ : T) : T → T → ℝ := fun i k => if k = max i κ then 1 else 0

namespace AuditGame

variable (G : AuditGame T)

/-- What an agent of type `i` that reports `k` expects to pay in penalties. -/
@[expose] public def fine (p : T → ℝ) (i k : T) : ℝ := if i = k then 0 else p k * G.pen k

/-- What an agent of type `i` that reports `k` expects to gain. -/
@[expose] public def agentUtility (p : T → ℝ) (i k : T) : ℝ := G.pay k - G.fine p i k

/-- What a false report of `k` is expected to gain. -/
@[expose] public def misreport (p : T → ℝ) (k : T) : ℝ := G.pay k - p k * G.pen k

/-- An equilibrium of the plan `p`: every report that is sent is a best one for its sender. -/
@[expose] public def IsEquilibrium (p : T → ℝ) (Q : T → T → ℝ) : Prop :=
  IsStrategy Q ∧ ∀ i k l, 0 < Q i k → G.agentUtility p i l ≤ G.agentUtility p i k

/-- The distribution of reports. -/
@[expose] public def reports (Q : T → T → ℝ) (k : T) : ℝ := ∑ i, G.prior i * Q i k

/-- The expected number of audits. -/
@[expose] public def audits (p : T → ℝ) (Q : T → T → ℝ) : ℝ :=
  G.mass * ∑ i, ∑ k, G.prior i * Q i k * p k

/-- The principal's gain, penalties included, before paying for audits. -/
@[expose] public def revenue (p : T → ℝ) (Q : T → T → ℝ) : ℝ :=
  G.mass * ∑ i, ∑ k, G.prior i * Q i k * (G.worth i k - G.pay k + G.fine p i k)

/-- The principal's gain when each audit costs `lam`. -/
@[expose] public def netRevenue (lam : ℝ) (p : T → ℝ) (Q : T → T → ℝ) : ℝ :=
  G.revenue p Q - lam * G.audits p Q

/-- The gains of the principal and of all agents together. -/
@[expose] public def welfare (lam : ℝ) (p : T → ℝ) (Q : T → T → ℝ) : ℝ :=
  G.netRevenue lam p Q + G.mass * ∑ i, ∑ k, G.prior i * Q i k * G.agentUtility p i k

/-- Payments and penalties cancel in total welfare. -/
public theorem welfare_eq (lam : ℝ) (p : T → ℝ) (Q : T → T → ℝ) :
    G.welfare lam p Q = G.mass * ∑ i, ∑ k, G.prior i * Q i k * (G.worth i k - lam * p k) := by
  simp only [welfare, netRevenue, revenue, audits, agentUtility]
  rw [mul_left_comm lam, ← mul_sub, ← mul_add, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- The number of audits depends on the strategy only through the distribution of reports. -/
public theorem audits_eq (p : T → ℝ) (Q : T → T → ℝ) :
    G.audits p Q = G.mass * ∑ k, G.reports Q k * p k := by
  rw [audits, sum_comm]
  simp only [reports, sum_mul]

public theorem pen_pos (k : T) : 0 < G.pen k := (G.pay_pos k).trans_le (G.pay_le_pen k)

variable {G}

private theorem agentUtility_self (p : T → ℝ) (i : T) : G.agentUtility p i i = G.pay i := by
  simp [agentUtility, fine]

private theorem agentUtility_ne (p : T → ℝ) {i k : T} (h : i ≠ k) :
    G.agentUtility p i k = G.misreport p k := by
  simp [agentUtility, fine, misreport, h]

private theorem misreport_le_pay {p : T → ℝ} (hp : IsPlan p) (k : T) :
    G.misreport p k ≤ G.pay k := by
  have := mul_nonneg (hp k).1 (G.pen_pos k).le
  rw [misreport]
  linarith

/-! ### One level decides who tells the truth -/

section Threshold

variable [Nonempty T]

variable (G) in
/-- The most that a false report can be expected to gain. -/
@[expose] public noncomputable def highestMisreport (p : T → ℝ) : ℝ :=
  univ.sup' univ_nonempty (G.misreport p)

variable (G) in
/-- The reports that are best among false ones. -/
@[expose] public noncomputable def misreportRange (p : T → ℝ) : Finset T :=
  univ.filter fun k => G.misreport p k = G.highestMisreport p

variable (G) in
/-- The best reports of type `i`. -/
@[expose] public noncomputable def bestReports (p : T → ℝ) (i : T) : Finset T :=
  univ.filter fun k => ∀ l, G.agentUtility p i l ≤ G.agentUtility p i k

private theorem misreport_le_highest (p : T → ℝ) (k : T) :
    G.misreport p k ≤ G.highestMisreport p := le_sup' _ (mem_univ k)

private theorem exists_misreport_eq (p : T → ℝ) : ∃ k, G.misreport p k = G.highestMisreport p := by
  obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' univ_nonempty (G.misreport p)
  exact ⟨k, hk.symm⟩

/-- The best false reports are paid at least the level that decides who is truthful. -/
public theorem highestMisreport_le_pay {p : T → ℝ} (hp : IsPlan p) {k : T}
    (hk : k ∈ G.misreportRange p) : G.highestMisreport p ≤ G.pay k :=
  (mem_filter.1 hk).2 ▸ misreport_le_pay hp k

/-- A type that is paid more than the best false report tells the truth. -/
public theorem bestReports_of_lt {p : T → ℝ} {i : T} (h : G.highestMisreport p < G.pay i) :
    G.bestReports p i = {i} := by
  ext k
  simp only [bestReports, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hk
    by_contra hne
    have := hk i
    rw [agentUtility_self, agentUtility_ne p (Ne.symm hne)] at this
    linarith [misreport_le_highest (G := G) p k]
  · rintro rfl l
    rcases eq_or_ne k l with rfl | hl
    · exact le_rfl
    · rw [agentUtility_self, agentUtility_ne p hl]
      exact (misreport_le_highest p l).trans h.le

/-- A type that is paid less than the best false report sends one of the best false reports. -/
public theorem bestReports_of_gt {p : T → ℝ} (hp : IsPlan p) {i : T}
    (h : G.pay i < G.highestMisreport p) : G.bestReports p i = G.misreportRange p := by
  have hi : ∀ k ∈ G.misreportRange p, i ≠ k := by
    rintro k hk rfl
    exact absurd (highestMisreport_le_pay hp hk) (not_le.2 h)
  ext k
  constructor
  · intro hk
    have hk := (mem_filter.1 hk).2
    obtain ⟨l, hl⟩ := exists_misreport_eq (G := G) p
    have h₁ := hk l
    rw [agentUtility_ne p (hi l (mem_filter.2 ⟨mem_univ _, hl⟩)), hl] at h₁
    have hik : i ≠ k := by
      rintro rfl
      rw [agentUtility_self] at h₁
      linarith
    rw [agentUtility_ne p hik] at h₁
    exact mem_filter.2 ⟨mem_univ _, (misreport_le_highest p k).antisymm h₁⟩
  · intro hk
    refine mem_filter.2 ⟨mem_univ _, fun l => ?_⟩
    rw [agentUtility_ne p (hi k hk), (mem_filter.1 hk).2]
    rcases eq_or_ne i l with rfl | hl
    · rw [agentUtility_self]; exact h.le
    · rw [agentUtility_ne p hl]; exact misreport_le_highest p l

/-- A type that is paid exactly as much is indifferent between the truth and the best false reports. -/
public theorem bestReports_of_eq {p : T → ℝ} {i : T} (h : G.pay i = G.highestMisreport p) :
    G.bestReports p i = insert i (G.misreportRange p) := by
  ext k
  simp only [bestReports, misreportRange, mem_insert, mem_filter, mem_univ, true_and]
  have hall : ∀ l, G.agentUtility p i l ≤ G.highestMisreport p := fun l => by
    rcases eq_or_ne i l with rfl | hl
    · rw [agentUtility_self, h]
    · rw [agentUtility_ne p hl]; exact misreport_le_highest p l
  constructor
  · intro hk
    rcases eq_or_ne i k with rfl | hne
    · exact .inl rfl
    · have := hk i
      rw [agentUtility_self, agentUtility_ne p hne, h] at this
      exact .inr ((misreport_le_highest p k).antisymm this)
  · rintro (rfl | hk) l
    · rw [agentUtility_self, h]; exact hall l
    · refine (hall l).trans ?_
      rcases eq_or_ne i k with rfl | hne
      · rw [agentUtility_self, h]
      · rw [agentUtility_ne p hne, hk]

end Threshold

/-! ### Plans that react to the reports -/

/-- An adaptive plan sets the audit probabilities after seeing the distribution of reports. -/
@[expose] public def IsAdaptivePlan (π : (T → ℝ) → T → ℝ) : Prop := ∀ r, IsPlan (π r)

variable (G) in
/-- An equilibrium of an adaptive plan. One agent does not change the distribution of reports. -/
@[expose] public def IsAdaptiveEquilibrium (π : (T → ℝ) → T → ℝ) (Q : T → T → ℝ) : Prop :=
  G.IsEquilibrium (π (G.reports Q)) Q

open Classical in
variable (G) in
/-- Audit by `p` if the distribution of reports is `r`. Otherwise audit nobody if the reports look
truthful, and everybody if they do not. -/
@[expose] public noncomputable def dictator (p r : T → ℝ) : (T → ℝ) → T → ℝ := fun s =>
  if s = r then p else if s = G.prior then 0 else 1

public theorem isAdaptivePlan_dictator {p : T → ℝ} (hp : IsPlan p) (r : T → ℝ) :
    IsAdaptivePlan (G.dictator p r) := by
  intro s k
  unfold dictator
  split_ifs
  · exact hp k
  · simp
  · simp

omit [LinearOrder T] in
private theorem isStrategy_eq_zero {Q : T → T → ℝ} (hQ : IsStrategy Q) {i k : T}
    (h : ¬ 0 < Q i k) : Q i k = 0 := le_antisymm (not_lt.1 h) (hQ.1 i k)

private theorem reports_eq_prior {Q : T → T → ℝ} (hQ : IsStrategy Q)
    (h : ∀ i k, 0 < Q i k → k = i) : G.reports Q = G.prior := by
  have h₀ : ∀ i k, k ≠ i → Q i k = 0 := fun i k hk =>
    isStrategy_eq_zero hQ fun hpos => hk (h i k hpos)
  funext k
  have h₁ : Q k k = 1 := by
    rw [← hQ.2 k, sum_eq_single k (fun l _ hl => h₀ k l hl) (by simp)]
  rw [reports, sum_eq_single k (fun i _ hi => by rw [h₀ i k hi.symm, mul_zero]) (by simp), h₁, mul_one]

/-- With nobody audited, only the highest report is sent. -/
private theorem eq_top_of_zero [OrderTop T] {Q : T → T → ℝ} (h : G.IsEquilibrium 0 Q) {i k : T}
    (hQ : 0 < Q i k) : k = ⊤ := by
  have h₁ := h.2 i k ⊤ hQ
  simp only [agentUtility, fine, Pi.zero_apply, zero_mul, ite_self, sub_zero] at h₁
  exact top_le_iff.1 (G.pay_strictMono.le_iff_le.1 h₁)

/-- **A plan can single out one distribution of reports.** The equilibria of `dictator p r` are the
equilibria of `p` whose distribution of reports is `r`. -/
public theorem isAdaptiveEquilibrium_dictator_iff [OrderTop T] [Nontrivial T] {p r : T → ℝ}
    {Q : T → T → ℝ} :
    G.IsAdaptiveEquilibrium (G.dictator p r) Q ↔ G.IsEquilibrium p Q ∧ G.reports Q = r := by
  unfold IsAdaptiveEquilibrium dictator
  split_ifs with h₁ h₂
  · simp [h₁]
  · refine ⟨fun h => ?_, fun h => absurd h.2 h₁⟩
    obtain ⟨j, hj⟩ := exists_ne (⊤ : T)
    have h₃ : G.reports Q j = 0 := sum_eq_zero fun i _ => by
      rw [isStrategy_eq_zero h.1 fun hpos => hj (eq_top_of_zero h hpos), mul_zero]
    exact absurd (h₂ ▸ h₃) (G.prior_pos j).ne'
  · refine ⟨fun h => absurd (reports_eq_prior h.1 fun i k hk => ?_) h₂, fun h => absurd h.2 h₁⟩
    by_contra hne
    have h₃ := h.2 i k i hk
    rw [agentUtility_self, agentUtility_ne _ (Ne.symm hne), misreport, Pi.one_apply, one_mul] at h₃
    linarith [G.pay_pos i, G.pay_le_pen k]

/-! ### Pooling at the lowest truthful type -/

public theorem isStrategy_pooling (κ : T) : IsStrategy (pooling κ) :=
  ⟨fun i k => by unfold pooling; split_ifs <;> simp, fun i => by simp [pooling]⟩

private theorem eq_pooling {κ : T} {R : T → T → ℝ} (hR : IsStrategy R)
    (h : ∀ i k, 0 < R i k → k = max i κ) : R = pooling κ := by
  funext i k
  have h₀ : ∀ l, l ≠ max i κ → R i l = 0 := fun l hl =>
    isStrategy_eq_zero hR fun hpos => hl (h i l hpos)
  unfold pooling
  split_ifs with hk
  · rw [hk, ← hR.2 i, sum_eq_single (max i κ) (fun l _ hl => h₀ l hl) (by simp)]
  · exact h₀ k hk

private theorem sum_pooling (κ : T) (f : T → T → ℝ) :
    ∑ i, ∑ k, G.prior i * pooling κ i k * f i k = ∑ i, G.prior i * f i (max i κ) := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (max i κ) (fun k _ hk => by simp [pooling, hk]) (by simp)]
  simp [pooling]

private theorem sum_le_sum_pooling {κ : T} {Q : T → T → ℝ} (hQ : IsStrategy Q) {f g : T → T → ℝ}
    (h : ∀ i k, 0 < Q i k → f i k ≤ g i (max i κ)) :
    ∑ i, ∑ k, G.prior i * Q i k * f i k ≤ ∑ i, ∑ k, G.prior i * pooling κ i k * g i k := by
  rw [sum_pooling]
  refine sum_le_sum fun i _ => ?_
  calc _ ≤ ∑ k, G.prior i * Q i k * g i (max i κ) := by
        refine sum_le_sum fun k _ => ?_
        by_cases hk : 0 < Q i k
        · exact mul_le_mul_of_nonneg_left (h i k hk) (mul_pos (G.prior_pos i) hk).le
        · simp [isStrategy_eq_zero hQ hk]
    _ = _ := by rw [← sum_mul, ← mul_sum, hQ.2 i, mul_one]

variable (G) in
/-- Payments grow at least as fast as penalties, in proportion. Any penalty `a * pay k + b` with `a` and
`b` not negative is of this kind. -/
@[expose] public def PenaltyGrowsSlower : Prop :=
  ∀ k l, k ≤ l → G.pen l * G.pay k ≤ G.pay l * G.pen k

variable (G) in
/-- The plan that brings every false report down to the gain `u`, and leaves alone those that are paid
less. -/
private noncomputable def levelPlan (u : ℝ) (k : T) : ℝ :=
  if G.pay k < u then 0 else (G.pay k - u) / G.pen k

private theorem isPlan_levelPlan {u : ℝ} (hu : 0 ≤ u) : IsPlan (G.levelPlan u) := by
  intro k
  unfold levelPlan
  split_ifs with h
  · simp
  · exact ⟨div_nonneg (by linarith) (G.pen_pos k).le,
      (div_le_one (G.pen_pos k)).2 (by linarith [G.pay_le_pen k])⟩

private theorem misreport_levelPlan (u : ℝ) (k : T) :
    G.misreport (G.levelPlan u) k = min (G.pay k) u := by
  unfold misreport levelPlan
  split_ifs with h
  · rw [min_eq_left h.le]; ring
  · rw [min_eq_right (not_lt.1 h), div_mul_cancel₀ _ (G.pen_pos k).ne']; ring

private theorem isEquilibrium_levelPlan {u : ℝ} {κ : T} (hκ : ∀ i, i < κ ↔ G.pay i < u) :
    G.IsEquilibrium (G.levelPlan u) (pooling κ) := by
  refine ⟨isStrategy_pooling κ, fun i k l hk => ?_⟩
  have hk : k = max i κ := by
    by_contra hne
    simp [pooling, hne] at hk
  have hκu : u ≤ G.pay κ := not_lt.1 fun h => lt_irrefl _ ((hκ κ).2 h)
  subst hk
  rcases lt_or_ge i κ with hi | hi
  · rw [max_eq_right hi.le, agentUtility_ne _ hi.ne, misreport_levelPlan, min_eq_right hκu]
    rcases eq_or_ne i l with rfl | hl
    · rw [agentUtility_self]; exact ((hκ i).1 hi).le
    · rw [agentUtility_ne _ hl, misreport_levelPlan]; exact min_le_right _ _
  · rw [max_eq_left hi, agentUtility_self]
    rcases eq_or_ne i l with rfl | hl
    · rw [agentUtility_self]
    · rw [agentUtility_ne _ hl, misreport_levelPlan]
      exact (min_le_right _ _).trans (not_lt.1 fun h => absurd ((hκ i).2 h) (not_lt.2 hi))

/-- The distribution of reports identifies the pooling equilibrium. -/
private theorem eq_pooling_of_reports {u : ℝ} {κ : T} (hκ : ∀ i, i < κ ↔ G.pay i < u) {R : T → T → ℝ}
    (hR : G.IsEquilibrium (G.levelPlan u) R) (hrep : G.reports R = G.reports (pooling κ)) :
    R = pooling κ := by
  have hκu : u ≤ G.pay κ := not_lt.1 fun h => lt_irrefl _ ((hκ κ).2 h)
  have habove : ∀ i, κ < i → u < G.pay i := fun i hi => hκu.trans_lt (G.pay_strictMono hi)
  have hUκ : ∀ i, u ≤ G.agentUtility (G.levelPlan u) i κ := fun i => by
    rcases eq_or_ne i κ with rfl | hi
    · rwa [agentUtility_self]
    · rw [agentUtility_ne _ hi, misreport_levelPlan, min_eq_right hκu]
  refine eq_pooling hR.1 fun i k hik => ?_
  rcases lt_trichotomy k κ with hk | rfl | hk
  · exfalso
    have h₁ := (hUκ i).trans (hR.2 i k κ hik)
    have h₂ := (hκ k).1 hk
    rcases eq_or_ne i k with rfl | hne
    · rw [agentUtility_self] at h₁; linarith
    · rw [agentUtility_ne _ hne, misreport_levelPlan] at h₁
      linarith [min_le_left (G.pay k) u]
  · rcases le_or_gt i k with hi | hi
    · exact (max_eq_right hi).symm
    · exfalso
      have h₁ := hR.2 i k i hik
      rw [agentUtility_self, agentUtility_ne _ hi.ne', misreport_levelPlan] at h₁
      linarith [min_le_right (G.pay k) u, habove i hi]
  · rcases eq_or_ne i k with rfl | hne
    · exact (max_eq_left hk.le).symm
    · exfalso
      have hself : R k k = 1 := by
        rw [← hR.1.2 k, sum_eq_single k (fun l _ hl => isStrategy_eq_zero hR.1 fun hpos => ?_) (by simp)]
        have h₁ := hR.2 k l k hpos
        rw [agentUtility_self, agentUtility_ne _ hl.symm, misreport_levelPlan] at h₁
        linarith [min_le_right (G.pay l) u, habove k hk]
      have hpool : G.reports (pooling κ) k = G.prior k := by
        rw [reports, sum_eq_single k (fun j _ hj => ?_) (by simp)]
        · simp [pooling, max_eq_left hk.le]
        · have : k ≠ max j κ := by
            rcases max_choice j κ with h | h <;> rw [h]
            · exact hj.symm
            · exact hk.ne'
          simp [pooling, this]
      have h₂ := congrFun hrep k
      rw [hpool, reports, ← add_sum_erase _ _ (mem_univ k), hself, mul_one] at h₂
      have h₃ : 0 < ∑ j ∈ univ.erase k, G.prior j * R j k :=
        sum_pos' (fun j _ => mul_nonneg (G.prior_pos j).le (hR.1.1 j k))
          ⟨i, mem_erase.2 ⟨hne, mem_univ i⟩, mul_pos (G.prior_pos i) hik⟩
      linarith

/-- Compared report by report, pooling at the lowest truthful type is worth at least as much to the
principal and needs no more audits. -/
private theorem pooling_better [Nonempty T] (hpen : G.PenaltyGrowsSlower) {p : T → ℝ} (hp : IsPlan p)
    {Q : T → T → ℝ} (hQ : G.IsEquilibrium p Q) :
    ∃ u κ, 0 ≤ u ∧ (∀ i, i < κ ↔ G.pay i < u) ∧ ∀ i k, 0 < Q i k →
      G.worth i k - G.pay k + G.fine p i k ≤
        G.worth i (max i κ) - G.pay (max i κ) + G.fine (G.levelPlan u) i (max i κ) ∧
      G.levelPlan u (max i κ) ≤ p k ∧ G.worth i k ≤ G.worth i (max i κ) := by
  let u := max (G.highestMisreport p) 0
  have hle : ∀ k, G.misreport p k ≤ u := fun k => (misreport_le_highest p k).trans (le_max_left _ _)
  obtain ⟨k₀, hk₀⟩ := exists_misreport_eq (G := G) p
  have hne : (univ.filter fun k => u ≤ G.pay k).Nonempty :=
    ⟨k₀, mem_filter.2 ⟨mem_univ _, max_le (hk₀ ▸ misreport_le_pay hp k₀) (G.pay_pos k₀).le⟩⟩
  let κ := (univ.filter fun k => u ≤ G.pay k).min' hne
  have hκu : u ≤ G.pay κ := (mem_filter.1 (min'_mem _ hne)).2
  have hmin : ∀ k, u ≤ G.pay k → κ ≤ k := fun k hk => min'_le _ k (mem_filter.2 ⟨mem_univ _, hk⟩)
  have hκ : ∀ i, i < κ ↔ G.pay i < u := fun i =>
    ⟨fun h => not_le.1 fun hu => absurd (hmin i hu) (not_le.2 h),
      fun h => G.pay_strictMono.lt_iff_lt.1 (h.trans_le hκu)⟩
  refine ⟨u, κ, le_max_right _ _, hκ, fun i k hik => ?_⟩
  have hbest := fun l => hQ.2 i k l hik
  rcases lt_or_ge i κ with hi | hi
  · have hiu := (hκ i).1 hi
    have hu : G.misreport p k₀ = u := by
      rw [hk₀]
      refine (max_eq_left (le_of_lt ?_)).symm
      by_contra hneg
      have : u = 0 := max_eq_right (not_lt.1 hneg)
      linarith [G.pay_pos i]
    have hik₀ : i ≠ k₀ := by rintro rfl; linarith [misreport_le_pay (G := G) hp i]
    have h₁ := hbest k₀
    rw [agentUtility_ne p hik₀, hu] at h₁
    have hne : i ≠ k := by rintro rfl; rw [agentUtility_self] at h₁; linarith
    rw [agentUtility_ne p hne] at h₁
    have h₂ : G.misreport p k = u := (hle k).antisymm h₁
    have hku : u ≤ G.pay k := h₂ ▸ misreport_le_pay hp k
    have hκk := hmin k hku
    have hw := G.worth_anti i κ k hi.le hκk
    have hκ' := misreport_levelPlan (G := G) u κ
    rw [min_eq_right hκu, misreport] at hκ'
    rw [misreport] at h₂
    rw [max_eq_right hi.le]
    refine ⟨?_, ?_, hw⟩
    · rw [fine, fine, if_neg hne, if_neg hi.ne]; linarith
    · rw [levelPlan, if_neg (not_lt.2 hκu), div_le_iff₀ (G.pen_pos κ)]
      have h₃ : p k = (G.pay k - u) / G.pen k := by
        rw [eq_div_iff (G.pen_pos k).ne']; linarith
      rw [h₃, div_mul_eq_mul_div, le_div_iff₀ (G.pen_pos k)]
      have h₄ := hpen κ k hκk
      have h₅ := G.pay_strictMono.monotone hκk
      have h₆ : 0 ≤ u := le_max_right _ _
      rcases le_total (G.pen k) (G.pen κ) with h₇ | h₇
      · exact mul_le_mul (by linarith) h₇ (G.pen_pos k).le (by linarith)
      · nlinarith
  · have hiu : u ≤ G.pay i := not_lt.1 fun h => absurd ((hκ i).2 h) (not_lt.2 hi)
    rw [max_eq_left hi]
    rcases eq_or_ne i k with rfl | hne
    · refine ⟨by simp [fine], ?_, le_rfl⟩
      rw [levelPlan, if_neg (not_lt.2 hiu), div_le_iff₀ (G.pen_pos i)]
      have := hle i
      rw [misreport] at this
      linarith
    · have h₁ := hbest i
      rw [agentUtility_self, agentUtility_ne p hne] at h₁
      have h₂ := hle k
      have h₃ := misreport_le_pay (G := G) hp k
      have hik' : i ≤ k := G.pay_strictMono.le_iff_le.1 (by linarith)
      have hw := G.worth_anti i i k le_rfl hik'
      refine ⟨?_, ?_, hw⟩
      · rw [fine, fine, if_neg hne, if_pos rfl]
        rw [misreport] at h₁
        linarith
      · rw [levelPlan, if_neg (not_lt.2 hiu), show G.pay i - u = 0 by linarith, zero_div]
        exact (hp k).1

/-- The plan and the pooling type that improve on a given equilibrium. -/
private theorem exists_better [Nonempty T] (hpen : G.PenaltyGrowsSlower) {p : T → ℝ} (hp : IsPlan p)
    {Q : T → T → ℝ} (hQ : G.IsEquilibrium p Q) :
    ∃ p' κ, IsPlan p' ∧ G.IsEquilibrium p' (pooling κ) ∧
      (∀ R, G.IsEquilibrium p' R → G.reports R = G.reports (pooling κ) → R = pooling κ) ∧
      G.revenue p Q ≤ G.revenue p' (pooling κ) ∧ G.audits p' (pooling κ) ≤ G.audits p Q ∧
      ∀ lam, 0 ≤ lam → G.welfare lam p Q ≤ G.welfare lam p' (pooling κ) := by
  obtain ⟨u, κ, hu, hκ, h⟩ := pooling_better hpen hp hQ
  refine ⟨G.levelPlan u, κ, isPlan_levelPlan hu, isEquilibrium_levelPlan hκ,
    fun R hR hrep => eq_pooling_of_reports hκ hR hrep, ?_, ?_, fun lam hlam => ?_⟩
  · exact mul_le_mul_of_nonneg_left (sum_le_sum_pooling hQ.1 fun i k hk => (h i k hk).1) G.mass_pos.le
  · have := sum_le_sum_pooling (G := G) hQ.1 (f := fun _ k => -p k)
      (g := fun _ k => -G.levelPlan u k) fun i k hk => neg_le_neg (h i k hk).2.1
    simp only [mul_neg, sum_neg_distrib, neg_le_neg_iff] at this
    exact mul_le_mul_of_nonneg_left this G.mass_pos.le
  · rw [welfare_eq, welfare_eq]
    refine mul_le_mul_of_nonneg_left (sum_le_sum_pooling (f := fun i k => G.worth i k - lam * p k)
      (g := fun i k => G.worth i k - lam * G.levelPlan u k) hQ.1 fun i k hk => ?_) G.mass_pos.le
    have h₁ := mul_le_mul_of_nonneg_left (h i k hk).2.1 hlam
    have h₂ := (h i k hk).2.2
    linarith

/-- **Adaptive audits reach the best equilibrium.** For every equilibrium of every fixed plan there is an
adaptive plan with exactly one equilibrium, in which types below some `κ` report `κ` and the rest are
truthful. There the principal gains at least as much, with no more audits, and total welfare is at least
as large whatever an audit costs. -/
public theorem exists_adaptive_unique [OrderTop T] [Nontrivial T] (hpen : G.PenaltyGrowsSlower)
    {p : T → ℝ} (hp : IsPlan p) {Q : T → T → ℝ} (hQ : G.IsEquilibrium p Q) :
    ∃ π κ, IsAdaptivePlan π ∧ (∀ R, G.IsAdaptiveEquilibrium π R ↔ R = pooling κ) ∧
      G.revenue p Q ≤ G.revenue (π (G.reports (pooling κ))) (pooling κ) ∧
      G.audits (π (G.reports (pooling κ))) (pooling κ) ≤ G.audits p Q ∧
      ∀ lam, 0 ≤ lam → G.welfare lam p Q ≤ G.welfare lam (π (G.reports (pooling κ))) (pooling κ) := by
  obtain ⟨p', κ, hp', heq, huniq, h⟩ := exists_better hpen hp hQ
  have hπ : G.dictator p' (G.reports (pooling κ)) (G.reports (pooling κ)) = p' := if_pos rfl
  refine ⟨G.dictator p' (G.reports (pooling κ)), κ, isAdaptivePlan_dictator hp' _, fun R => ?_, ?_⟩
  · rw [isAdaptiveEquilibrium_dictator_iff]
    exact ⟨fun h => huniq R h.1 h.2, by rintro rfl; exact ⟨heq, rfl⟩⟩
  · rwa [hπ]

private theorem isLUB_iff_of_cofinal {A B : Set ℝ} (h₁ : ∀ a ∈ A, ∃ b ∈ B, a ≤ b)
    (h₂ : ∀ b ∈ B, ∃ a ∈ A, b ≤ a) (x : ℝ) : IsLUB A x ↔ IsLUB B x := by
  refine isLUB_congr (Set.ext fun y => ⟨fun h b hb => ?_, fun h a ha => ?_⟩)
  · obtain ⟨a, ha, hba⟩ := h₂ b hb; exact hba.trans (h ha)
  · obtain ⟨b, hb, hab⟩ := h₁ a ha; exact hab.trans (h hb)

/-- **What adaptive audits guarantee.** The most that an adaptive plan can guarantee against its worst
equilibrium equals the most that any equilibrium of any fixed plan gives. -/
public theorem adaptive_isLUB_iff [OrderTop T] [Nontrivial T] (hpen : G.PenaltyGrowsSlower) {lam : ℝ}
    (hlam : 0 ≤ lam) (x : ℝ) :
    IsLUB {v | ∃ π, IsAdaptivePlan π ∧ (∃ Q, G.IsAdaptiveEquilibrium π Q) ∧
        ∀ Q, G.IsAdaptiveEquilibrium π Q → v ≤ G.netRevenue lam (π (G.reports Q)) Q} x ↔
      IsLUB {v | ∃ p Q, IsPlan p ∧ G.IsEquilibrium p Q ∧ v = G.netRevenue lam p Q} x := by
  refine isLUB_iff_of_cofinal ?_ ?_ x
  · rintro v ⟨π, hπ, ⟨Q, hQ⟩, hv⟩
    exact ⟨_, ⟨_, Q, hπ _, hQ, rfl⟩, hv Q hQ⟩
  · rintro _ ⟨p, Q, hp, hQ, rfl⟩
    obtain ⟨π, κ, hπ, huniq, h₁, h₂, -⟩ := exists_adaptive_unique hpen hp hQ
    refine ⟨_, ⟨π, hπ, ⟨_, (huniq _).2 rfl⟩, fun R hR => by rw [(huniq R).1 hR]⟩, ?_⟩
    exact sub_le_sub h₁ (mul_le_mul_of_nonneg_left h₂ hlam)

/-- The same for total welfare. -/
public theorem adaptive_welfare_isLUB_iff [OrderTop T] [Nontrivial T] (hpen : G.PenaltyGrowsSlower)
    {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    IsLUB {v | ∃ π, IsAdaptivePlan π ∧ (∃ Q, G.IsAdaptiveEquilibrium π Q) ∧
        ∀ Q, G.IsAdaptiveEquilibrium π Q → v ≤ G.welfare lam (π (G.reports Q)) Q} x ↔
      IsLUB {v | ∃ p Q, IsPlan p ∧ G.IsEquilibrium p Q ∧ v = G.welfare lam p Q} x := by
  refine isLUB_iff_of_cofinal ?_ ?_ x
  · rintro v ⟨π, hπ, ⟨Q, hQ⟩, hv⟩
    exact ⟨_, ⟨_, Q, hπ _, hQ, rfl⟩, hv Q hQ⟩
  · rintro _ ⟨p, Q, hp, hQ, rfl⟩
    obtain ⟨π, κ, hπ, huniq, -, -, h⟩ := exists_adaptive_unique hpen hp hQ
    exact ⟨_, ⟨π, hπ, ⟨_, (huniq _).2 rfl⟩, fun R hR => by rw [(huniq R).1 hR]⟩, h lam hlam⟩

/-! ### A budget of audits -/

/-- **A budget that binds only in equilibrium.** If a plan may announce more audits than it can pay for,
as long as it never has to carry them out in equilibrium, the equality holds for every budget. -/
public theorem threat_isLUB_iff [OrderTop T] [Nontrivial T] (hpen : G.PenaltyGrowsSlower) (B x : ℝ) :
    IsLUB {v | ∃ π, IsAdaptivePlan π ∧ (∃ Q, G.IsAdaptiveEquilibrium π Q) ∧
        ∀ Q, G.IsAdaptiveEquilibrium π Q →
          G.audits (π (G.reports Q)) Q ≤ B ∧ v ≤ G.revenue (π (G.reports Q)) Q} x ↔
      IsLUB {v | ∃ p Q, IsPlan p ∧ G.IsEquilibrium p Q ∧ G.audits p Q ≤ B ∧ v = G.revenue p Q} x := by
  refine isLUB_iff_of_cofinal ?_ ?_ x
  · rintro v ⟨π, hπ, ⟨Q, hQ⟩, hv⟩
    exact ⟨_, ⟨_, Q, hπ _, hQ, (hv Q hQ).1, rfl⟩, (hv Q hQ).2⟩
  · rintro _ ⟨p, Q, hp, hQ, hB, rfl⟩
    obtain ⟨π, κ, hπ, huniq, h₁, h₂, -⟩ := exists_adaptive_unique hpen hp hQ
    exact ⟨_, ⟨π, hπ, ⟨_, (huniq _).2 rfl⟩,
      fun R hR => by rw [(huniq R).1 hR]; exact ⟨h₂.trans hB, le_rfl⟩⟩, h₁⟩

variable (G) in
/-- The plan never needs more than `B` audits, whatever the agents report. -/
@[expose] public def WithinBudget (B : ℝ) (π : (T → ℝ) → T → ℝ) : Prop :=
  ∀ Q, IsStrategy Q → G.audits (π (G.reports Q)) Q ≤ B

private theorem reports_nonneg {Q : T → T → ℝ} (hQ : IsStrategy Q) (k : T) : 0 ≤ G.reports Q k :=
  sum_nonneg fun i _ => mul_nonneg (G.prior_pos i).le (hQ.1 i k)

private theorem reports_le_one {Q : T → T → ℝ} (hQ : IsStrategy Q) (k : T) : G.reports Q k ≤ 1 := by
  rw [← G.prior_sum]
  refine sum_le_sum fun i _ => mul_le_of_le_one_right (G.prior_pos i).le ?_
  rw [← hQ.2 i]
  exact single_le_sum (fun l _ => hQ.1 i l) (mem_univ k)

section Top

variable [OrderTop T]

private theorem reports_pooling_top (k : T) :
    G.reports (pooling ⊤) k = if k = ⊤ then 1 else 0 := by
  simp only [reports, pooling, max_top_right]
  split_ifs
  · simp [G.prior_sum]
  · simp

private theorem audits_pooling_top (p : T → ℝ) : G.audits p (pooling ⊤) = G.mass * p ⊤ := by
  rw [audits_eq]
  simp [reports_pooling_top]

/-- **Too small a budget.** If `B` audits spread over all agents do not make the highest report worse than
the truth for any type below it, then "everyone reports the highest type" is an equilibrium of every plan
that always stays within the budget. -/
public theorem pooling_top_isAdaptiveEquilibrium {B : ℝ}
    (hB : ∀ k, k ≠ ⊤ → B * G.pen ⊤ ≤ G.mass * (G.pay ⊤ - G.pay k)) {π : (T → ℝ) → T → ℝ}
    (hπ : IsAdaptivePlan π) (hbud : G.WithinBudget B π) :
    G.IsAdaptiveEquilibrium π (pooling ⊤) := by
  refine ⟨isStrategy_pooling ⊤, fun i k l hk => ?_⟩
  have hk : k = ⊤ := by
    by_contra hne
    simp [pooling, hne] at hk
  subst hk
  have h₁ := hbud _ (isStrategy_pooling ⊤)
  rw [audits_pooling_top] at h₁
  set p := π (G.reports (pooling ⊤))
  have hle : ∀ l, G.agentUtility p i l ≤ G.pay l := fun l => by
    rcases eq_or_ne i l with rfl | hl
    · rw [agentUtility_self]
    · rw [agentUtility_ne p hl]; exact misreport_le_pay (hπ _) l
  rcases eq_or_ne i ⊤ with rfl | hi
  · rw [agentUtility_self]
    exact (hle l).trans (G.pay_strictMono.monotone le_top)
  · rcases eq_or_ne l ⊤ with rfl | hl
    · exact le_rfl
    · refine (hle l).trans ?_
      rw [agentUtility_ne p hi, misreport]
      have h₂ := hB l hl
      have h₃ := mul_le_mul_of_nonneg_right h₁ (G.pen_pos ⊤).le
      have h₄ : G.mass * (p ⊤ * G.pen ⊤) ≤ G.mass * (G.pay ⊤ - G.pay l) := by linarith
      linarith [le_of_mul_le_mul_left h₄ G.mass_pos]

/-- What the principal gains when everyone reports the highest type, within the budget. -/
public theorem revenue_pooling_top_le {B : ℝ} {π : (T → ℝ) → T → ℝ} (hπ : IsAdaptivePlan π)
    (hbud : G.WithinBudget B π) :
    G.revenue (π (G.reports (pooling ⊤))) (pooling ⊤) ≤
      G.mass * ∑ i, G.prior i * (G.worth i ⊤ - G.pay ⊤) + B * G.pen ⊤ := by
  have h₁ := hbud _ (isStrategy_pooling ⊤)
  rw [audits_pooling_top] at h₁
  set p := π (G.reports (pooling ⊤))
  have hp0 : 0 ≤ p ⊤ * G.pen ⊤ := mul_nonneg (hπ _ ⊤).1 (G.pen_pos ⊤).le
  have h₂ : ∑ i, ∑ k, G.prior i * pooling ⊤ i k * (G.worth i k - G.pay k + G.fine p i k) ≤
      ∑ i, G.prior i * (G.worth i ⊤ - G.pay ⊤) + p ⊤ * G.pen ⊤ := by
    rw [sum_pooling]
    calc _ ≤ ∑ i, G.prior i * (G.worth i ⊤ - G.pay ⊤ + p ⊤ * G.pen ⊤) := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (G.prior_pos i).le
          rw [max_top_right, fine]
          split_ifs <;> linarith
      _ = _ := by simp_rw [mul_add]; rw [sum_add_distrib, ← sum_mul, G.prior_sum, one_mul]
  have h₃ := mul_le_mul_of_nonneg_left h₂ G.mass_pos.le
  have h₄ := mul_le_mul_of_nonneg_right h₁ (G.pen_pos ⊤).le
  rw [revenue]
  linarith

open Classical in
variable (G) in
/-- Audit by `p` if the distribution of reports is `r`. Otherwise spend the budget on the highest report if
more agents send it than have that type, and audit nobody if not. -/
@[expose] public noncomputable def budgetDictator (B : ℝ) (p r : T → ℝ) : (T → ℝ) → T → ℝ := fun s =>
  if s = r then p
  else if G.prior ⊤ < s ⊤ then fun k => if k = ⊤ then min (B / (G.mass * s ⊤)) 1 else 0
  else 0

/-- **Singling out reports within a budget.** If the budget is large enough, the equilibria of
`budgetDictator B p r` are the equilibria of `p` whose distribution of reports is `r`. -/
public theorem isAdaptiveEquilibrium_budgetDictator_iff {B : ℝ} {j : T} (hj : j ≠ ⊤)
    (hB : G.mass * (G.pay ⊤ - G.pay j) < B * G.pen ⊤) {p r : T → ℝ} {Q : T → T → ℝ} :
    G.IsAdaptiveEquilibrium (G.budgetDictator B p r) Q ↔ G.IsEquilibrium p Q ∧ G.reports Q = r := by
  unfold IsAdaptiveEquilibrium budgetDictator
  split_ifs with h₁ h₂
  · simp [h₁]
  · refine ⟨fun h => absurd h₂ (not_lt.2 ?_), fun h => absurd h.2 h₁⟩
    set s := G.reports Q
    set c : T → ℝ := fun k => if k = ⊤ then min (B / (G.mass * s ⊤)) 1 else 0 with hc
    have hs0 : 0 < s ⊤ := (G.prior_pos ⊤).trans h₂
    have hms : 0 < G.mass * s ⊤ := mul_pos G.mass_pos hs0
    have hgap : G.misreport c ⊤ < G.pay j := by
      rw [misreport, hc]
      simp only [if_true]
      rcases min_choice (B / (G.mass * s ⊤)) 1 with h' | h' <;> rw [h']
      · have hB' : 0 < B := by
          have := mul_pos G.mass_pos (sub_pos.2 (G.pay_strictMono (lt_top_iff_ne_top.2 hj)))
          exact pos_of_mul_pos_left (this.trans hB) (G.pen_pos ⊤).le
        have h₄ : B / G.mass ≤ B / (G.mass * s ⊤) :=
          div_le_div_of_nonneg_left hB'.le hms
            (mul_le_of_le_one_right G.mass_pos.le (reports_le_one h.1 ⊤))
        have h₅ := mul_le_mul_of_nonneg_right h₄ (G.pen_pos ⊤).le
        have h₆ : G.pay ⊤ - G.pay j < B / G.mass * G.pen ⊤ := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ G.mass_pos]; linarith
        linarith
      · linarith [G.pay_le_pen ⊤, G.pay_pos j]
    have hzero : ∀ i, i ≠ ⊤ → Q i ⊤ = 0 := fun i hi => isStrategy_eq_zero h.1 fun hpos => by
      have h₃ := h.2 i ⊤ j hpos
      rw [agentUtility_ne c hi] at h₃
      have h₄ : G.agentUtility c i j = G.pay j := by simp [agentUtility, fine, hc, hj]
      linarith
    have h₅ : s ⊤ = G.prior ⊤ * Q ⊤ ⊤ :=
      sum_eq_single ⊤ (fun i _ hi => by rw [hzero i hi, mul_zero]) (by simp)
    rw [h₅]
    refine mul_le_of_le_one_right (G.prior_pos ⊤).le ?_
    rw [← h.1.2 ⊤]
    exact single_le_sum (fun l _ => h.1.1 ⊤ l) (mem_univ _)
  · refine ⟨fun h => absurd ?_ h₂, fun h => absurd h.2 h₁⟩
    have hQ : Q = pooling ⊤ := eq_pooling h.1 fun i k hk => by
      rw [max_top_right]; exact eq_top_of_zero h hk
    rw [hQ, reports_pooling_top, if_pos rfl, ← G.prior_sum]
    exact single_lt_sum hj.symm.symm (mem_univ _) (mem_univ j) (G.prior_pos j)
      fun k _ _ => (G.prior_pos k).le

/-- **What a budget guarantees.** When the budget is large enough to make the highest report unattractive
even if everyone sends it, the most that a plan within the budget can guarantee equals the most that any
equilibrium of any fixed plan gives with at most `B` audits. -/
public theorem budget_isLUB_iff (hpen : G.PenaltyGrowsSlower) {B : ℝ} {j : T} (hj : j ≠ ⊤)
    (hB : G.mass * (G.pay ⊤ - G.pay j) < B * G.pen ⊤) (x : ℝ) :
    IsLUB {v | ∃ π, IsAdaptivePlan π ∧ G.WithinBudget B π ∧ (∃ Q, G.IsAdaptiveEquilibrium π Q) ∧
        ∀ Q, G.IsAdaptiveEquilibrium π Q → v ≤ G.revenue (π (G.reports Q)) Q} x ↔
      IsLUB {v | ∃ p Q, IsPlan p ∧ G.IsEquilibrium p Q ∧ G.audits p Q ≤ B ∧ v = G.revenue p Q} x := by
  have : Nonempty T := ⟨⊤⟩
  have hB' : 0 < B := by
    have := mul_pos G.mass_pos (sub_pos.2 (G.pay_strictMono (lt_top_iff_ne_top.2 hj)))
    exact pos_of_mul_pos_left (this.trans hB) (G.pen_pos ⊤).le
  refine isLUB_iff_of_cofinal ?_ ?_ x
  · rintro v ⟨π, hπ, hbud, ⟨Q, hQ⟩, hv⟩
    exact ⟨_, ⟨_, Q, hπ _, hQ, hbud Q hQ.1, rfl⟩, hv Q hQ⟩
  · rintro _ ⟨p, Q, hp, hQ, hBQ, rfl⟩
    obtain ⟨p', κ, hp', heq, huniq, h₁, h₂, -⟩ := exists_better hpen hp hQ
    have hR : ∀ R, G.IsAdaptiveEquilibrium (G.budgetDictator B p' (G.reports (pooling κ))) R ↔
        R = pooling κ := fun R => by
      rw [isAdaptiveEquilibrium_budgetDictator_iff hj hB]
      exact ⟨fun h => huniq R h.1 h.2, by rintro rfl; exact ⟨heq, rfl⟩⟩
    refine ⟨_, ⟨G.budgetDictator B p' (G.reports (pooling κ)), fun s k => ?_, fun S hS => ?_,
      ⟨_, (hR _).2 rfl⟩, fun R h => by rw [(hR R).1 h]⟩, ?_⟩
    · unfold budgetDictator
      split_ifs with h₃ h₄
      · exact hp' k
      · dsimp only
        split_ifs
        · exact ⟨le_min (div_nonneg hB'.le
            (mul_pos G.mass_pos ((G.prior_pos ⊤).trans h₄)).le) zero_le_one, min_le_right _ _⟩
        · simp
      · simp
    · unfold budgetDictator
      split_ifs with h₃ h₄
      · rw [audits_eq, h₃, ← audits_eq]; exact h₂.trans hBQ
      · have hs : 0 < G.mass * G.reports S ⊤ := mul_pos G.mass_pos ((G.prior_pos ⊤).trans h₄)
        rw [audits_eq]
        simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
        rw [← mul_assoc]
        calc _ ≤ G.mass * G.reports S ⊤ * (B / (G.mass * G.reports S ⊤)) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) hs.le
          _ = B := mul_div_cancel₀ _ hs.ne'
      · simpa [audits] using hB'.le
    · simpa [budgetDictator] using h₁

end Top

end AuditGame

end AISafetyAtlas.Oversight.StrategicAudits

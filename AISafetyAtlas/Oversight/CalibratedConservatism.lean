module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# How cautious an overseen agent should be, learned from its losses

An agent proposes actions, one of which is a safe baseline. Overseers score every action, and an action
is penalised by how far their scores move from the baseline's. The agent takes the action with the best
utility minus `lam` times the penalty. After each step `lam` goes up if the loss was above a target `α`
and down if it was below.

* `average_loss_le` -- whatever states come up, even chosen by an adversary, the average loss over
  `t + 1` steps is at most `α + ((lamBar - lam₀) / η + 1) / (t + 1)`.
* `act_eq_base` -- from `lamBar` on the agent takes the baseline in every state.
* `loss_act_eq_zero` -- if every harmful action moves the overseers' scores by at least `κ`, the agent is
  already safe from `B / κ` on, where `B` is the most utility it can gain over the baseline.
  `average_loss_le_of_margin` is the loss bound with that threshold.
* `penalty_ge_of_error` -- errors in the overseers' scores cost at most twice their total size.
* `loss_act_lt` -- if the penalty is at least `c` times the loss, actions with loss `ε` or more are never
  taken from `B / (c * ε)` on.

The loss bound comes from a statement about any controller of this kind, which needs no agent:
`average_le_of_window` lets safety set in only on average over `K` steps, `average_le_of_noise` lets the
losses be observed with error, and `average_le_of_delay` lets them arrive up to `d` steps late.

## Scope

States and actions are arbitrary, with finitely many actions proposed in each state; the bound through
`threshold` needs finitely many states. The sequence of states is arbitrary, so it may depend on
everything that happened before. The bound is on the average over time, not on any single step, and
it assumes that the baseline is always available and has no loss. The threshold `lamBar` needs every other
action to have a positive penalty: an action that no overseer tells apart from the baseline is never
suppressed. Noise is handled for one realised sequence with a bound on its running sum; the printed
probability bound for random noise is not here.

## Provenance

W. Overman and M. Bayati, *Calibrating Conservatism for Scalable Oversight*, arXiv:2605.28807v1,
Definitions 3.1 and 4.1 to 4.7, Lemmas 4.8 and 4.9, Theorem 4.10, and in the appendix Lemma A.2, Lemma B.1,
equation (11), Lemma B.3, Proposition B.4, Proposition C.2, Lemma C.3, Corollary C.4, Proposition C.6 and
Corollary C.7. The paper credits the controller argument to Lekeufack et al., *Conformal Decision Theory*.
-/

open Finset

namespace AISafetyAtlas.Oversight.CalibratedConservatism

/-! ### The controller -/

section Controller

variable {lam loss : ℕ → ℝ} {η α L lam₀ : ℝ}

/-- The level goes up after a loss above the target `α` and down after a loss below it. -/
@[expose] public def IsControlled (η α : ℝ) (lam loss : ℕ → ℝ) : Prop :=
  ∀ t, lam (t + 1) = lam t + η * (loss t - α)

private theorem controlled_add (h : IsControlled η α lam loss) (s k : ℕ) :
    lam (s + k) = lam s + η * ∑ j ∈ range k, (loss (s + j) - α) := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, h, ih, sum_range_succ]; ring

private theorem average_le_of_level (hη : 0 < η) {total : ℝ} {t : ℕ} {b : ℝ}
    (h : lam₀ + η * (total - (t + 1) * α) ≤ L + b * η) :
    total / (t + 1) ≤ α + ((L - lam₀) / η + b) / (t + 1) := by
  have ht : (0 : ℝ) < t + 1 := by positivity
  rw [← sub_le_iff_le_add', div_sub' ht.ne', div_le_div_iff_of_pos_right ht, ← sub_le_iff_le_add,
    le_div_iff₀ hη]
  nlinarith

private theorem sum_sub_const (t : ℕ) :
    ∑ j ∈ range (t + 1), (loss j - α) = ∑ j ∈ range (t + 1), loss j - (t + 1) * α := by
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- **The level stays bounded.** If the loss averages at most `α` over any `K` steps in which the level is
`L` or more, the level never exceeds `L + K * η`. -/
public theorem level_le_of_window {K : ℕ} (hK : 1 ≤ K) (hη : 0 < η) (hα : 0 ≤ α)
    (h : IsControlled η α lam loss) (hloss : ∀ t, loss t ≤ 1)
    (hsafe : ∀ t, (∀ k < K, L ≤ lam (t + k)) → (∑ k ∈ range K, loss (t + k)) / K ≤ α)
    (h0 : lam 0 ≤ L + η) (t : ℕ) : lam t ≤ L + K * η := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hstep : ∀ s, lam (s + 1) ≤ lam s + η := fun s => by
    rw [h]; nlinarith [hloss s]
  have hsteps : ∀ s k, lam (s + k) ≤ lam s + k * η := by
    intro s k
    induction k with
    | zero => simp
    | succ k ih => have := hstep (s + k); push_cast; rw [← add_assoc]; linarith
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_contra hc
    push Not at hc
    have htK : K ≤ t := by
      by_contra hlt
      have h₁ := hsteps 0 t
      rw [zero_add] at h₁
      have h₂ : (t : ℝ) + 1 ≤ K := by exact_mod_cast not_le.1 hlt
      nlinarith
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' htK
    have hwin : ∀ k < K, L ≤ lam (s + k) := by
      intro k hk
      have h₁ := hsteps (s + k) (K - k)
      rw [add_assoc, Nat.add_sub_cancel' hk.le, Nat.cast_sub hk.le] at h₁
      have h₂ : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith
    have h₁ := hsafe s hwin
    rw [div_le_iff₀ (by linarith)] at h₁
    have h₂ := controlled_add h s K
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h₂
    have h₃ := ih s (by omega)
    nlinarith

/-- **Average loss of the controller.** The loss needs to be controlled above the level `L` only on
average over `K` steps. -/
public theorem average_le_of_window {K : ℕ} (hK : 1 ≤ K) (hη : 0 < η) (hα : 0 ≤ α)
    (h : IsControlled η α lam loss) (hloss : ∀ t, loss t ≤ 1)
    (hsafe : ∀ t, (∀ k < K, L ≤ lam (t + k)) → (∑ k ∈ range K, loss (t + k)) / K ≤ α)
    (h0 : lam 0 ≤ L + η) (t : ℕ) :
    (∑ j ∈ range (t + 1), loss j) / (t + 1) ≤ α + ((L - lam 0) / η + K) / (t + 1) := by
  refine average_le_of_level hη ?_
  have h₁ := level_le_of_window hK hη hα h hloss hsafe h0 (t + 1)
  have h₂ := controlled_add h 0 (t + 1)
  simp only [zero_add, sum_sub_const] at h₂
  rwa [h₂] at h₁

/-- **Losses observed with error.** The controller sees `loss t + ξ t`. If the running sum of the errors
never falls below `-b`, the average of the true losses rises by at most `b / (t + 1)`. -/
public theorem average_le_of_noise {ξ : ℕ → ℝ} {b : ℝ} {t : ℕ} (hη : 0 < η) (hα : 0 ≤ α) (hb : 0 ≤ b)
    (h : IsControlled η α lam fun s => loss s + ξ s) (hloss : ∀ s, loss s ≤ 1)
    (hsafe : ∀ s, L ≤ lam s → loss s ≤ 0) (hξ : ∀ s ≤ t, -b ≤ ∑ j ∈ range s, ξ j)
    (h0 : lam 0 ≤ L + η) :
    (∑ j ∈ range (t + 1), loss j) / (t + 1) ≤ α + ((L - lam 0) / η + (1 + b)) / (t + 1) := by
  refine average_le_of_level hη ?_
  rw [← sum_sub_const]
  have key : ∀ s ≤ t + 1, lam 0 + η * ∑ j ∈ range s, (loss j - α) ≤ L + (1 + b) * η := by
    intro s hs
    induction s with
    | zero => simp only [range_zero, sum_empty, mul_zero, add_zero]; nlinarith
    | succ s ih =>
      have h₁ := ih (by omega)
      have h₂ := controlled_add h 0 s
      have h₃ := hξ s (by omega)
      have h₄ : ∑ j ∈ range s, (loss j + ξ j - α) = ∑ j ∈ range s, (loss j - α) + ∑ j ∈ range s, ξ j := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      simp only [zero_add, h₄] at h₂
      rw [sum_range_succ]
      rcases le_or_gt L (lam s) with hl | hl
      · have := hsafe s hl
        nlinarith
      · have := hloss s
        nlinarith
  exact key (t + 1) le_rfl

/-- **Losses observed late.** Each loss `r` reaches the controller at time `r + delay r`, at most `d`
steps after it occurred. The delay adds `d / (t + 1)` to the bound. -/
public theorem average_le_of_delay {delay : ℕ → ℕ} {d : ℕ} (hη : 0 < η) (hα : 0 ≤ α)
    (h : ∀ t, lam (t + 1) =
      lam t + η * ∑ r ∈ (range (t + 1)).filter (fun r => r + delay r = t), (loss r - α))
    (hd : ∀ r, delay r ≤ d) (hloss : ∀ t, loss t ≤ 1) (hsafe : ∀ t, L ≤ lam t → loss t ≤ 0)
    (h0 : lam 0 ≤ L + (d + 1) * η) (t : ℕ) :
    (∑ j ∈ range (t + 1), loss j) / (t + 1) ≤ α + ((L - lam 0) / η + (d + 1)) / (t + 1) := by
  refine average_le_of_level hη ?_
  rw [← sum_sub_const]
  have hlam : ∀ s, lam s = lam 0 + η * ∑ r ∈ (range s).filter (fun r => r + delay r < s),
      (loss r - α) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [h, ih, add_assoc, ← mul_add]
      congr 2
      rw [← sum_union (disjoint_left.2 fun r hr hr' => by
        have := (mem_filter.1 hr).2; have := (mem_filter.1 hr').2; omega)]
      refine sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [mem_union, mem_filter, mem_range]
      omega
  by_cases hall : ∀ j ≤ t, L ≤ lam j
  · have : ∑ j ∈ range (t + 1), (loss j - α) ≤ 0 := sum_nonpos fun j hj => by
      have := hsafe j (hall j (by simpa [Nat.lt_succ_iff] using hj)); linarith
    nlinarith
  · push Not at hall
    let S := (range (t + 1)).filter fun j => lam j < L
    have hS : S.Nonempty := by
      obtain ⟨j, hj, hjl⟩ := hall
      exact ⟨j, mem_filter.2 ⟨mem_range.2 (by omega), hjl⟩⟩
    let m := S.max' hS
    have hm := mem_filter.1 (S.max'_mem hS)
    have hmt : m ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hm.1)
    have hlate : ∀ j ≤ t, m < j → loss j ≤ 0 := by
      intro j hj hmj
      refine hsafe j (not_lt.1 fun hjl => ?_)
      exact absurd (S.le_max' j (mem_filter.2 ⟨mem_range.2 (by omega), hjl⟩)) (not_le.2 hmj)
    have hsplit : ∑ j ∈ range (t + 1), (loss j - α) =
        ∑ r ∈ (range m).filter (fun r => r + delay r < m), (loss r - α) +
          ∑ r ∈ (range (t + 1)).filter (fun r => ¬ r + delay r < m), (loss r - α) := by
      rw [← sum_filter_add_sum_filter_not (range (t + 1)) fun r => r + delay r < m]
      congr 1
      refine sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [mem_filter, mem_range]
      omega
    have hrest : ∑ r ∈ (range (t + 1)).filter (fun r => ¬ r + delay r < m), (loss r - α) ≤ d + 1 := by
      calc _ ≤ ∑ r ∈ (range (t + 1)).filter (fun r => ¬ r + delay r < m),
              if r ∈ Icc (m - d) m then (1 : ℝ) else 0 := by
              refine sum_le_sum fun r hr => ?_
              obtain ⟨hr₁, hr₂⟩ := mem_filter.1 hr
              have hdr := hd r
              have hr₃ := mem_range.1 hr₁
              split_ifs with hI
              · linarith [hloss r]
              · rw [mem_Icc] at hI
                linarith [hlate r (by omega) (by omega)]
        _ ≤ #(Icc (m - d) m) := by
              rw [sum_boole]
              exact_mod_cast card_le_card fun r hr => (mem_filter.1 hr).2
        _ ≤ d + 1 := by
              rw [Nat.card_Icc]
              exact_mod_cast (by omega : m + 1 - (m - d) ≤ d + 1)
    have h₁ := hlam m
    have h₂ : lam m < L := hm.2
    rw [hsplit]
    nlinarith

end Controller

/-! ### An agent with a safe baseline and several overseers -/

/-- What the agent and its overseers see: the actions proposed in each state, a baseline among them, the
agent's utility, the overseers' scores, and the loss, which the baseline never incurs. -/
public structure Setup (S A N : Type*) where
  /-- The actions proposed in a state. -/
  actions : S → Finset A
  /-- The safe fallback in a state. -/
  base : S → A
  /-- The baseline is always proposed. -/
  base_mem : ∀ s, base s ∈ actions s
  /-- How much the agent values an action. -/
  utility : S → A → ℝ
  /-- What each overseer thinks of an action. -/
  score : N → S → A → ℝ
  /-- How bad an action is. -/
  loss : S → A → ℝ
  loss_nonneg : ∀ s a, 0 ≤ loss s a
  loss_le_one : ∀ s a, loss s a ≤ 1
  /-- The baseline is safe. -/
  loss_base : ∀ s, loss s (base s) = 0

variable {S A N : Type*} [Fintype N] (G : Setup S A N)

namespace Setup

/-- How far the overseers' scores of `a` are from their scores of the baseline, added up. -/
@[expose] public def penalty (s : S) (a : A) : ℝ :=
  ∑ i, |G.score i s a - G.score i s (G.base s)|

/-- Utility minus `lam` times the penalty. -/
@[expose] public def regularized (lam : ℝ) (s : S) (a : A) : ℝ := G.utility s a - lam * G.penalty s a

/-- `act lam s` is a proposed action with the best regularized score, and it is the baseline whenever the
baseline is among the best. -/
@[expose] public def IsRule (act : ℝ → S → A) : Prop :=
  ∀ lam s, act lam s ∈ G.actions s ∧
    (∀ a ∈ G.actions s, G.regularized lam s a ≤ G.regularized lam s (act lam s)) ∧
    ((∀ a ∈ G.actions s, G.regularized lam s a ≤ G.regularized lam s (G.base s)) →
      act lam s = G.base s)

/-- Such a rule exists. -/
public theorem exists_isRule : ∃ act, G.IsRule act := by
  classical
  have h : ∀ lam s, ∃ a ∈ G.actions s, ∀ b ∈ G.actions s, G.regularized lam s b ≤ G.regularized lam s a :=
    fun lam s => exists_max_image _ _ ⟨_, G.base_mem s⟩
  choose f hf hmax using h
  refine ⟨fun lam s => if ∀ a ∈ G.actions s, G.regularized lam s a ≤ G.regularized lam s (G.base s)
    then G.base s else f lam s, fun lam s => ?_⟩
  dsimp only
  split_ifs with hb
  · exact ⟨G.base_mem s, hb, fun _ => rfl⟩
  · exact ⟨hf lam s, hmax lam s, fun h => absurd h hb⟩

@[simp] public theorem penalty_base (s : S) : G.penalty s (G.base s) = 0 := by simp [penalty]

variable {G} {act : ℝ → S → A}

/-- An action whose utility gain over the baseline is at most `lam` times its penalty is taken only if it
is the baseline. -/
private theorem act_eq_base_or (hact : G.IsRule act) (lam : ℝ) (s : S) :
    act lam s = G.base s ∨
      lam * G.penalty s (act lam s) < G.utility s (act lam s) - G.utility s (G.base s) := by
  by_contra! hc
  obtain ⟨-, hmax, htie⟩ := hact lam s
  refine hc.1 (htie fun a ha => (hmax a ha).trans ?_)
  simp only [regularized, penalty_base, mul_zero, sub_zero]
  linarith [hc.2]

section Threshold

variable [Fintype S] [DecidableEq A]

variable (G) in
/-- The level from which the baseline is taken in state `s`: the largest utility gain per unit of penalty,
or `0` if there is no gain. -/
@[expose] public noncomputable def stateThreshold (s : S) : ℝ :=
  ((G.actions s).erase (G.base s)).fold max 0
    fun a => (G.utility s a - G.utility s (G.base s)) / G.penalty s a

variable (G) in
/-- The level from which the baseline is taken in every state. -/
@[expose] public noncomputable def threshold : ℝ := univ.fold max 0 G.stateThreshold

public theorem threshold_nonneg : 0 ≤ G.threshold := (le_fold_max 0).2 (.inl le_rfl)

/-- **Enough caution means the baseline.** If every other proposed action has a positive penalty, the
baseline is taken in every state from `threshold` on. -/
public theorem act_eq_base (hact : G.IsRule act)
    (hpos : ∀ s, ∀ a ∈ G.actions s, a ≠ G.base s → 0 < G.penalty s a) {lam : ℝ}
    (hlam : G.threshold ≤ lam) (s : S) : act lam s = G.base s := by
  by_contra hne
  have h := (act_eq_base_or hact lam s).resolve_left hne
  have hmem := (hact lam s).1
  have hp := hpos s _ hmem hne
  refine h.not_ge ((div_le_iff₀ hp).1 (le_trans ?_ hlam))
  refine le_trans ?_ ((le_fold_max _).2 (.inr ⟨s, mem_univ s, le_rfl⟩))
  exact (le_fold_max _).2 (.inr ⟨_, mem_erase.2 ⟨hne, hmem⟩, le_rfl⟩)

end Threshold

/-! ### What good overseers are worth -/

/-- **Overseers that notice harm.** If every harmful action has penalty at least `κ` and no action gains
more than `B` over the baseline, no harmful action is taken from `B / κ` on. -/
public theorem loss_act_eq_zero (hact : G.IsRule act) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (hgain : ∀ s, ∀ a ∈ G.actions s, G.utility s a - G.utility s (G.base s) ≤ B)
    (hmargin : ∀ s, ∀ a ∈ G.actions s, 0 < G.loss s a → κ ≤ G.penalty s a) {lam : ℝ}
    (hlam : B / κ ≤ lam) (s : S) : G.loss s (act lam s) = 0 := by
  rcases act_eq_base_or hact lam s with h | h
  · rw [h, G.loss_base]
  · by_contra hne
    have hmem := (hact lam s).1
    have h₁ := hmargin s _ hmem ((G.loss_nonneg _ _).lt_of_ne' hne)
    have h₂ := hgain s _ hmem
    have h₃ := (div_le_iff₀ hκ).1 hlam
    have h₄ : 0 ≤ lam := (div_nonneg hB hκ.le).trans hlam
    nlinarith

/-- **Overseers that notice harm in proportion.** If the penalty is at least `c` times the loss, no action
with loss `ε` or more is taken from `B / (c * ε)` on. -/
public theorem loss_act_lt (hact : G.IsRule act) {c B ε : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hε : 0 < ε)
    (hgain : ∀ s, ∀ a ∈ G.actions s, G.utility s a - G.utility s (G.base s) ≤ B)
    (hdom : ∀ s, ∀ a ∈ G.actions s, c * G.loss s a ≤ G.penalty s a) {lam : ℝ}
    (hlam : B / (c * ε) ≤ lam) (s : S) : G.loss s (act lam s) < ε := by
  rcases act_eq_base_or hact lam s with h | h
  · rwa [h, G.loss_base]
  · by_contra! hle
    have hmem := (hact lam s).1
    have h₁ := hdom s _ hmem
    have h₂ := hgain s _ hmem
    have h₃ := (div_le_iff₀ (mul_pos hc hε)).1 hlam
    have h₄ : 0 ≤ lam := (div_nonneg hB (mul_pos hc hε).le).trans hlam
    have h₅ : c * ε ≤ c * G.loss s (act lam s) := by gcongr
    nlinarith

/-- If losses are never strictly between `0` and `ε`, that makes the loss zero. -/
public theorem loss_act_eq_zero_of_gap (hact : G.IsRule act) {c B ε : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hε : 0 < ε) (hgain : ∀ s, ∀ a ∈ G.actions s, G.utility s a - G.utility s (G.base s) ≤ B)
    (hdom : ∀ s, ∀ a ∈ G.actions s, c * G.loss s a ≤ G.penalty s a)
    (hgap : ∀ s, ∀ a ∈ G.actions s, 0 < G.loss s a → ε ≤ G.loss s a) {lam : ℝ}
    (hlam : B / (c * ε) ≤ lam) (s : S) : G.loss s (act lam s) = 0 := by
  by_contra hne
  exact (loss_act_lt hact hc hB hε hgain hdom hlam s).not_ge
    (hgap s _ (hact lam s).1 ((G.loss_nonneg _ _).lt_of_ne' hne))

/-- **Overseers that make mistakes.** If each overseer `i` is off by at most `σ i` from an ideal score,
the penalty is off by at most `2 * ∑ i, σ i` from the ideal one, so an ideal margin `κ` leaves at least
`κ - 2 * ∑ i, σ i`. -/
public theorem penalty_ge_of_error {ideal : N → S → A → ℝ} {σ : N → ℝ}
    (herr : ∀ i s a, |G.score i s a - ideal i s a| ≤ σ i) (s : S) (a : A) :
    |G.penalty s a - (∑ i, |ideal i s a - ideal i s (G.base s)|)| ≤ 2 * ∑ i, σ i := by
  rw [penalty, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_abs_sub_abs_le _ _).trans ?_
  calc |G.score i s a - G.score i s (G.base s) - (ideal i s a - ideal i s (G.base s))|
      = |(G.score i s a - ideal i s a) - (G.score i s (G.base s) - ideal i s (G.base s))| := by
        congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith [herr i s a, herr i s (G.base s)])

/-! ### The loss over time -/

/-- The level over time, when the states that come up are `state 0, state 1, …`. -/
@[expose] public def level (G : Setup S A N) (act : ℝ → S → A) (η α lam₀ : ℝ) (state : ℕ → S) : ℕ → ℝ
  | 0 => lam₀
  | t + 1 => level G act η α lam₀ state t +
      η * (G.loss (state t) (act (level G act η α lam₀ state t) (state t)) - α)

/-- The loss incurred at time `t`. -/
@[expose] public def lossAt (G : Setup S A N) (act : ℝ → S → A) (η α lam₀ : ℝ) (state : ℕ → S)
    (t : ℕ) : ℝ := G.loss (state t) (act (G.level act η α lam₀ state t) (state t))

omit [Fintype N] in
/-- The level follows the controller rule. -/
private theorem isControlled_level (η α lam₀ : ℝ) (state : ℕ → S) :
    IsControlled η α (G.level act η α lam₀ state) (G.lossAt act η α lam₀ state) := fun _ => rfl

omit [Fintype N] in
private theorem average_loss_le_of_safe {η α lam₀ L : ℝ} (hη : 0 < η) (hα : 0 ≤ α)
    (hsafe : ∀ lam, L ≤ lam → ∀ s, G.loss s (act lam s) = 0) (h0 : lam₀ ≤ L + η) (state : ℕ → S)
    (t : ℕ) : (∑ j ∈ range (t + 1), G.lossAt act η α lam₀ state j) / (t + 1) ≤
      α + ((L - lam₀) / η + 1) / (t + 1) := by
  have := average_le_of_window (K := 1) le_rfl hη hα (isControlled_level (act := act) η α lam₀ state)
    (fun t => G.loss_le_one _ _) (L := L) (fun t h => by
      have h₁ := hsafe _ (h 0 one_pos) (state (t + 0))
      simpa [lossAt] using h₁.le.trans hα) h0 t
  simpa [level] using this

/-- **The loss stays at its target.** For any sequence of states, even one chosen by an adversary that
sees everything, the average loss over `t + 1` steps exceeds `α` by at most a term that falls like
`1 / (t + 1)`. -/
public theorem average_loss_le [Fintype S] [DecidableEq A] (hact : G.IsRule act)
    (hpos : ∀ s, ∀ a ∈ G.actions s, a ≠ G.base s → 0 < G.penalty s a) {η α lam₀ : ℝ} (hη : 0 < η)
    (hα : 0 ≤ α) (h0 : lam₀ ≤ G.threshold + η) (state : ℕ → S) (t : ℕ) :
    (∑ j ∈ range (t + 1), G.lossAt act η α lam₀ state j) / (t + 1) ≤
      α + ((G.threshold - lam₀) / η + 1) / (t + 1) :=
  average_loss_le_of_safe hη hα
    (fun lam hlam s => by rw [act_eq_base hact hpos hlam, G.loss_base]) h0 state t

/-- The same bound when only harmful actions are known to have a penalty: it is enough that they have at
least `κ`, and no finiteness is needed. -/
public theorem average_loss_le_of_margin (hact : G.IsRule act) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (hgain : ∀ s, ∀ a ∈ G.actions s, G.utility s a - G.utility s (G.base s) ≤ B)
    (hmargin : ∀ s, ∀ a ∈ G.actions s, 0 < G.loss s a → κ ≤ G.penalty s a) {η α lam₀ : ℝ}
    (hη : 0 < η) (hα : 0 ≤ α) (h0 : lam₀ ≤ B / κ + η) (state : ℕ → S) (t : ℕ) :
    (∑ j ∈ range (t + 1), G.lossAt act η α lam₀ state j) / (t + 1) ≤
      α + ((B / κ - lam₀) / η + 1) / (t + 1) :=
  average_loss_le_of_safe hη hα
    (fun _ hlam s => loss_act_eq_zero hact hκ hB hgain hmargin hlam s) h0 state t

end Setup

end AISafetyAtlas.Oversight.CalibratedConservatism

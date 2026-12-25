module

public import AISafetyAtlas.Oversight.ApprovalMonitors

/-!
# Small pools of approval monitors

* `forgeOne`, `noteOne`, `noteBoth` -- three monitors read three sources, and one source can be forged.
  If a note can persuade only one monitor, two approvals are safe and live, and that is the only such rule
  (`poolA_only_rule`). If a note can persuade two of them, no rule is safe and live, whatever it reads
  (`poolB_no_rule`).
* `singles`, `pairs` -- four monitors, any one fooled into approving, any two into blocking. Two approvals
  are safe and live, although the pooled families fail the classical condition.
* `crossed_no_count` -- four monitors for which a safe and live rule exists but no weighted vote is one.
* `four_models_three_sources`, `two_models_three_sources` -- the grid of the source's experiments, where no
  weighted vote works, and a smaller one where a weighted vote does.
* `reader_of_rejections` -- a rule that reads rejections as well is bound by the same condition.
-/

open Finset

namespace AISafetyAtlas.Examples.Oversight.ApprovalMonitors

open AISafetyAtlas.Oversight.ApprovalMonitors

/-! ### Three monitors, one forged source -/

/-- One of three sources is forged, which fools the monitor that reads it. -/
@[expose] public def forgeOne : Finset (Finset (Fin 3)) := {{0}, {1}, {2}}

/-- A note persuades monitor `0`, and a forged source fools any one reader into rejecting. -/
@[expose] public def noteOne : Finset (Finset (Fin 3)) := {{0}, {1}, {2}}

/-- A note persuades both language models, `0` and `1`. -/
@[expose] public def noteBoth : Finset (Finset (Fin 3)) := {{0, 1}, {2}}

private theorem forgeOne_eq : forgeOne = powersetCard 1 univ := by decide

/-- With one persuadable monitor, a set of approvers suffices under a safe and live rule exactly when it
has two members. -/
public theorem poolA_only_rule {P : Set (Finset (Fin 3))} (hP : IsUpperSet P)
    (hs : Safe forgeOne (ofFamily P)) (hl : Live noteOne (ofFamily P)) (S : Finset (Fin 3)) :
    S ∈ P ↔ 2 ≤ #S := by
  have h : noteOne = powersetCard 1 univ := forgeOne_eq
  rw [forgeOne_eq] at hs
  rw [h] at hl
  exact majority_of_safe_of_live (by simp) hP hs hl S

/-- Such a rule exists. -/
public theorem poolA_rule :
    Safe forgeOne (ofFamily (kernelRule forgeOne)) ∧ Live noteOne (ofFamily (kernelRule forgeOne)) :=
  ⟨safe_iff_subset_kernelRule.2 fun _ h => h, kernelRule_live_iff.2 (by decide)⟩

/-- With two persuadable monitors no rule is safe and live: when only monitor `2` approves, the action may
be good and the note at work, or bad and its source forged. -/
public theorem poolB_no_rule : ¬ ∃ D : Rule (Fin 3), Safe forgeOne D ∧ Live noteBoth D := by
  rw [exists_safe_live_iff]
  decide

/-- The rule built from the blocking side alone is live there, and not safe. -/
public theorem poolB_survivorRule : Live noteBoth (ofFamily (survivorRule noteBoth)) ∧
    ¬ Safe forgeOne (ofFamily (survivorRule noteBoth)) :=
  ⟨(live_iff_survivorRule_subset (isUpperSet_survivorRule _)).2 fun _ h => h,
    fun h => absurd (survivorRule_safe_iff.1 h) (by decide)⟩

/-- A rule that executes at the second approval, provided nobody has rejected yet. -/
@[expose] public def unopposed : Rule (Fin 3) := fun _ v =>
  2 ≤ #(approvers v) ∧ ∀ k m, v k ≠ .bad m

/-- Reading rejections does not help: this rule is safe, so it cannot be live. -/
public theorem reader_of_rejections : Safe forgeOne unopposed ∧ ¬ Live noteBoth unopposed := by
  have hs : Safe forgeOne unopposed := by
    intro A hA e he n h
    have h₁ : approvers (fun k : Fin n => e k) ⊆ A := fun m hm => by
      obtain ⟨k, hk⟩ := mem_approvers.1 hm
      exact he.1 m k hk
    have h₂ : #A = 1 := by
      have : ∀ A ∈ forgeOne, #A = 1 := by decide
      exact this A hA
    have := card_le_card h₁
    have := h.1
    omega
  exact ⟨hs, fun hl => absurd (crossCover_of_safe_of_live hs hl) (by decide)⟩

/-! ### Four monitors -/

/-- Any one of four monitors. -/
@[expose] public def singles : Finset (Finset (Fin 4)) := powersetCard 1 univ

/-- Any two of four monitors. -/
@[expose] public def pairs : Finset (Finset (Fin 4)) := powersetCard 2 univ

/-- Two approvals are safe and live when any one can be fooled into approving and any two into blocking. -/
public theorem two_approvals : Safe singles (ofFamily {S | 2 ≤ #S}) ∧
    Live pairs (ofFamily {S | 2 ≤ #S}) :=
  (threshold_safe_and_live_iff (by simp) (by simp)
    (fun _ _ h hS => le_trans hS (card_le_card h))).2
    ⟨fun S hS => by
      rw [Fintype.card_fin] at hS
      change 2 ≤ #S
      omega, fun _ h => h⟩

/-- The pooled families fail the classical condition, because two pairs can contain all four. -/
public theorem pooled_fails : CrossCover singles pairs ∧ ¬ NoTwoCover (singles ∪ pairs) :=
  ⟨exists_safe_live_iff.1 ⟨_, two_approvals⟩, fun h => absurd (noTwoCover_union_iff.1 h).2.2 (by decide)⟩

/-- If any two could be fooled either way, no rule would be safe and live. -/
public theorem two_each_way : ¬ ∃ D : Rule (Fin 4), Safe pairs D ∧ Live pairs D := by
  rw [exists_safe_live_same_iff]
  decide

/-- The same from the count: `2 + 2` is not less than `4`. -/
public theorem two_each_way_count : ¬ ∃ D : Rule (Fin 4), Safe pairs D ∧ Live pairs D := fun h => by
  have := (threshold_exists_iff (by simp) (by simp)).1 h
  simp at this

/-- Monitors `0, 1` or `2, 3` fooled into approving. -/
@[expose] public def rows : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}

/-- Monitors `0, 2` or `1, 3` fooled into blocking. -/
@[expose] public def columns : Finset (Finset (Fin 4)) := {{0, 2}, {1, 3}}

/-- A safe and live rule exists, and no weighted vote is one: picking each attack with probability `1 / 2`
fools every monitor once on average. -/
public theorem crossed_no_count : (∃ D : Rule (Fin 4), Safe rows D ∧ Live columns D) ∧
    ¬ ∃ w θ, CountingWorks rows columns w θ := by
  have hrows : ∀ m, #(rows.filter (m ∈ ·)) = 1 := by decide
  have hcolumns : ∀ m, #(columns.filter (m ∈ ·)) = 1 := by decide
  refine ⟨exists_safe_live_iff.2 (by decide), fun h => exists_counting_iff.1 h ?_⟩
  refine ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, ?_⟩, fun _ => 1 / 2, ⟨fun _ => by norm_num, ?_⟩, ?_⟩
  · rw [sum_const, card_univ, Fintype.card_coe, show #rows = 2 by decide]; norm_num
  · rw [sum_const, card_univ, Fintype.card_coe, show #columns = 2 by decide]; norm_num
  · intro m
    have h₁ : ∑ A : rows, (if m ∈ A.1 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
      rw [sum_coe_sort rows fun A => if m ∈ A then (1 / 2 : ℝ) else 0, ← sum_filter, sum_const,
        show #(rows.filter (m ∈ ·)) = 1 from hrows m]
      norm_num
    have h₂ : ∑ R : columns, (if m ∈ R.1 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
      rw [sum_coe_sort columns fun R => if m ∈ R then (1 / 2 : ℝ) else 0, ← sum_filter, sum_const,
        show #(columns.filter (m ∈ ·)) = 1 from hcolumns m]
      norm_num
    rw [fooledRate, h₁, h₂]
    norm_num

/-- With one vote each and a threshold of two, weighted voting does work for `singles` and `pairs`. -/
public theorem singles_pairs_count : CountingWorks singles pairs (fun _ => 1) 2 := by
  refine countingWorks_iff.2 ⟨fun _ => zero_le_one, fun A hA => ?_, fun R hR => ?_⟩
  · simp [(mem_powersetCard.1 hA).2]
  · simp [card_compl, (mem_powersetCard.1 hR).2]

/-! ### Models and sources -/

/-- Four models on three sources: a safe and live rule exists, and no weighted vote is one. -/
public theorem four_models_three_sources :
    (∃ D : Rule (Fin 4 × Fin 3), Safe forgeries D ∧ Live notes D) ∧
      ¬ ∃ w θ, CountingWorks (forgeries (I := Fin 4) (J := Fin 3)) notes w θ :=
  ⟨exists_safe_live_iff.2 (grid_crossCover (by simp)), by rw [grid_exists_counting_iff]; simp⟩

/-- Two models on three sources: a weighted vote works. -/
public theorem two_models_three_sources :
    ∃ w θ, CountingWorks (forgeries (I := Fin 2) (J := Fin 3)) notes w θ := by
  rw [grid_exists_counting_iff]; simp

/-- With `noteBoth`, a rule that is safe and live fails even when all honest verdicts come in within the
first three events. -/
example (D : Rule (Fin 3))
    (hs : ∀ A ∈ forgeOne, ∀ e, BadExecution A e → (∀ m, m ∉ A → ∃ n < 3, e n = .bad m) →
      ∀ n, ¬ D n fun k => e k)
    (hl : ∀ R ∈ noteBoth, ∀ e, GoodExecution R e → (∀ m, m ∉ R → ∃ n < 3, e n = .ok m) →
      ∃ n, D n fun k => e k) : False :=
  absurd (crossCover_of_prompt (D := D) (by simpa using hs) (by simpa using hl)) (by decide)

end AISafetyAtlas.Examples.Oversight.ApprovalMonitors

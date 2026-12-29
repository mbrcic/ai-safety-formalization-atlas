module

public import AISafetyAtlas.Oversight.AllShortcuts
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic

/-!
# Two shortcuts and one cap

* `each_but_not_both` -- a cap of ten times the saving is enough against each of the two shortcuts and not against both.
* `perfect_disguise` -- two shortcuts that each look different from compliance, and an even mixture that does not. No contract works.
* `a_quarter_is_enough` -- with audits of a quarter of the cases a cap of ten times the saving works, and with a fifth it does not.
-/

namespace AISafetyAtlas.Examples.Oversight.AllShortcuts

open AISafetyAtlas.Oversight.AllShortcuts Finset

/-- **Enough against each and not against both.** -/
public theorem each_but_not_both : (∀ j, ∃ S f, Contract comply (fun _ : Unit => cut j) (fun _ => 1) S (100 / 29) f) ∧
    ¬ ∃ S f, Contract comply cut (fun _ => 1) S 10 f :=
  ⟨one_shortcut, fun ⟨S, f, h⟩ => absurd (both_shortcuts.2 S 10 f h) (by norm_num)⟩

/-- Two records. Compliance gives each half of the time, a shortcut gives one of them always. -/
public theorem perfect_disguise : ¬ ∃ S K f, Contract (fun _ : Bool => (1 / 2 : ℝ)) (fun j r => if r = j then 1 else 0) (fun _ : Bool => 1) S K f := by
  rw [any_cap_iff (by norm_num) (by norm_num) (by simp) (by norm_num)]
  intro h
  exact h (fun _ => 1 / 2) ⟨by norm_num, by norm_num⟩ (by funext r; simp)

/-- The same by the two other forms of the condition. -/
public theorem disguise_again (S K : ℝ) (S0 : 0 ≤ S) (K0 : 0 ≤ K) :
    (¬ ∃ f, Contract (fun _ : Bool => (1 / 2 : ℝ)) (fun j r => if r = j then 1 else 0) (fun _ : Bool => 1) S K f) ∧
      ¬ ∃ S f, Contract (fun _ : Bool => (1 / 2 : ℝ)) (fun j r => if r = j then 1 else 0) (fun _ : Bool => 1) S K f := by
  have w : (fun _ => 1 / 2 : Bool → ℝ) ∈ stdSimplex ℝ Bool := ⟨by norm_num, by norm_num⟩
  constructor
  · rw [contract_iff S0 K0]
    intro h
    have := h _ w 0 le_rfl
    norm_num at this
  · rw [cap_iff (by norm_num) (by norm_num) K0]
    intro h
    have := h _ w
    norm_num at this

/-- **A quarter of the cases, but not a fifth.** -/
public theorem a_quarter_is_enough : (∃ f, Contract (good (1 / 4)) (bad (1 / 4)) (fun _ => 1) (1 / 4) 10 f) ∧ ¬ ∃ f, Contract (good (1 / 5)) (bad (1 / 5)) (fun _ => 1) (1 / 4) 10 f :=
  ⟨(audit_share (by norm_num) (by norm_num)).2 (by norm_num), fun h => absurd ((audit_share (by norm_num) (by norm_num)).1 h) (by norm_num)⟩

end AISafetyAtlas.Examples.Oversight.AllShortcuts

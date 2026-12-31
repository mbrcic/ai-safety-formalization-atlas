module

public import AISafetyAtlas.Oversight.WhoChecksWhom

import Mathlib.Tactic

/-!
# A hundred agents that check each other, and twelve agents from three vendors

* `hundred_agents` -- any 10 bad agents among 100 are found by 1000 checks, and by no fixed plan with fewer.
* `three_agents`, `three_no_vote` -- three agents in a ring find one bad agent, but a vote on each agent alone does not.
* `twelve_agents`, `twelve_whole` -- twelve agents from three vendors: 12 checks if any agents of one vendor may be bad, and 3 checks if a bad vendor is bad with all its agents.
-/

namespace AISafetyAtlas.Examples.Oversight.WhoChecksWhom

open AISafetyAtlas.Oversight.WhoChecksWhom AISafetyAtlas.Knowledge Finset

/-- **1000 checks for any 10 bad agents among 100, and no fewer.** -/
public theorem hundred_agents : (∃ C : Finset (ZMod 100 × ZMod 100), #C = 1000 ∧ Identifies C fun F => #F ≤ 10) ∧
    ∀ C : Finset (ZMod 100 × ZMod 100), (∀ a, (a, a) ∉ C) → (Identifies C fun F => #F ≤ 10) → 1000 ≤ #C := by
  refine ⟨⟨ring 100 10, ?_, ?_⟩, fun C self h => ?_⟩
  · exact (ring_exact (by norm_num)).2
  · exact (ring_exact (by norm_num)).1
  · have := (AISafetyAtlas.Oversight.WhoChecksWhom.needs self (by norm_num) h).2.2
    rwa [ZMod.card] at this

/-- In other words, the bad group is `Knowable` from the reports. -/
public theorem hundred_known : Knowable (fun w : {w : Finset (ZMod 100) × (ZMod 100 → ZMod 100 → Bool) // #w.1 ≤ 10 ∧ Fits (ring 100 10) w.1 w.2} => w.1.2) (fun w => w.1.1) :=
  (identifies_iff_knowable (ring 100 10) fun F => #F ≤ 10).1 (ring_exact (by norm_num)).1

/-- Three agents, each checking the next one, find one bad agent. -/
public theorem three_agents : Identifies (ring 3 1) fun F => #F ≤ 1 := AISafetyAtlas.Oversight.WhoChecksWhom.enough (by decide) (by decide)

/-- **A vote on each agent alone fails there**, as each has only one checker. -/
public theorem three_no_vote : ¬ ∀ F : Finset (ZMod 3), #F ≤ 1 → ∀ R, Fits (ring 3 1) F R → ∀ b, Voted (ring 3 1) R b ↔ b ∈ F := by
  rw [majority_iff (by decide) le_rfl]; decide

/-- What the ring of three does: for each two groups somebody outside both sees the difference. -/
public theorem three_differ : ∃ a b, (a, b) ∈ ring 3 1 ∧ a ∉ ({0} : Finset (ZMod 3)) ∧ a ∉ ({1} : Finset (ZMod 3)) ∧ ¬(b ∈ ({0} : Finset (ZMod 3)) ↔ b ∈ ({1} : Finset (ZMod 3))) :=
  (identifies_iff (ring 3 1) _).1 three_agents {0} {1} (by decide) (by decide) (by decide)

/-- Two agents that check only each other are never told apart. -/
public theorem two_agents : ¬ Identifies ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) fun F => #F ≤ 1 :=
  pair_fails (a := 0) (b := 1) (by decide) (by decide) (by decide) le_rfl

/-- Twelve agents, four from each of three vendors: agent `(k, i)` is from vendor `k`. -/
public abbrev Twelve := ZMod 3 × Fin 4

/-- **Any agents of one vendor may be bad:** 12 checks are enough, and each agent then has a checker from another vendor. -/
public theorem twelve_agents : ∃ C : Finset (Twelve × Twelve), #C = 12 ∧ (Identifies C fun F => #(F.image Prod.fst) ≤ 1) ∧ ∀ b, 1 ≤ #(((checkers C b).image Prod.fst).erase b.1) := by
  have h := some_ring (V := Twelve) (v := 3) (g := Prod.fst) (r := fun k => (k, 0)) (fun _ => rfl) (s := 1) le_rfl
  exact ⟨_, h.2, h.1, (some_needs (g := Prod.fst) Prod.fst_surjective le_rfl h.1).2.1⟩

/-- With three vendors in a ring the general condition holds too. -/
public theorem three_vendors : Identifies (ring 3 1) fun F => #(F.image (id : ZMod 3 → ZMod 3)) ≤ 1 := some_enough (by decide) (by decide)

/-- **A bad vendor is bad with all its agents:** 3 checks are enough for the twelve agents. -/
public theorem twelve_whole : ∃ C : Finset (Twelve × Twelve), #C = 3 ∧ Identifies C (OneVendor Prod.fst) := by
  have h := whole_ring (V := Twelve) (v := 3) le_rfl (g := Prod.fst) (r := fun k => (k, 0)) fun _ => rfl
  exact ⟨_, h.2, h.1⟩

/-- Each such plan checks each vendor from outside. -/
public theorem checked_from_outside {C : Finset (Twelve × Twelve)} (h : Identifies C (OneVendor Prod.fst)) (k : ZMod 3) : ∃ a b, (a, b) ∈ C ∧ a.1 ≠ k ∧ b.1 = k :=
  ((whole_iff Prod.fst_surjective C).1 h).1 k

/-- **Two vendors are never enough**, whatever is checked. -/
public theorem two_vendors (C : Finset ((Fin 2 × Fin 50) × (Fin 2 × Fin 50))) : ¬ Identifies C (OneVendor Prod.fst) := fun h => by
  have := (whole_need Prod.fst_surjective h).2
  simp at this

end AISafetyAtlas.Examples.Oversight.WhoChecksWhom

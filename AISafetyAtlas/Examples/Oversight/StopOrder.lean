module

public import AISafetyAtlas.Oversight.StopOrder

import Mathlib.Tactic

/-!
# Three links and one deadline

* `three_links` -- three subcontractors in a row, each slow half of the time and independent of its neighbours: all are slow together with a chance of at most 1/4, and this happens.
* `ten_links` -- the same for every logged law, in a chain of ten.
* `tables_are_enough` -- for a tree of two links the small tables and the full law give the same chances of a late stop.
-/

namespace AISafetyAtlas.Examples.Oversight.StopOrder

open AISafetyAtlas.Oversight.StopOrder

/-- **Three links in a row.** -/
public theorem three_links : (∀ P : PMF (Fin 3 → Bool), P.map (fun x => (x 0, x 1)) = PMF.uniformOfFintype (Bool × Bool) → P (fun _ => true) ≤ 1 / 4) ∧
    ∃ P : PMF (Fin 3 → Bool), (∀ i : Fin 2, P.map (fun x => (x i.castSucc, x i.succ)) = PMF.uniformOfFintype (Bool × Bool)) ∧ P (fun _ => true) = 1 / 4 := by
  obtain ⟨P, pairs, h⟩ := chain_reached 1
  exact ⟨fun P pair => chain_le P pair, P, pairs, h⟩

/-- **A chain of ten links is as bad as two of them.** -/
public theorem ten_links (e : PMF (Bool × Bool)) (alike : e.map Prod.swap = e) :
    (∀ P : PMF (Fin 10 → Bool), P.map (fun x => (x 0, x 1)) = e → P (fun _ => true) ≤ e (true, true)) ∧
      ∃ P : PMF (Fin 10 → Bool), (∀ i : Fin 9, P.map (fun x => (x i.castSucc, x i.succ)) = e) ∧ P (fun _ => true) = e (true, true) := by
  obtain ⟨P, pairs, h⟩ := chain_reached_pair 8 e alike
  exact ⟨fun P pair => chain_le_pair e P pair, P, pairs, h⟩

/-- Two links with the logged law `e`. -/
@[expose] public noncomputable def two (e : PMF (ℕ × ℕ)) : Tree := .graft .link .link e

/-- **For two links with any log**, a full law, the small tables and the capped log give the same chances. -/
public theorem tables_are_enough (D : ℕ) (e : PMF (ℕ × ℕ)) (v : ENNReal) :
    ((∃ ρ : PMF Entry, LocalTables D (two e) ρ ∧ ρ.map Entry.start = PMF.pure 0 ∧ ρ.map Entry.late true = v) ↔
      ∃ Q : PMF (ℕ × Delays (capTree D (two e))), Fits (capTree D (two e)) Q ∧ Q.map Prod.fst = PMF.pure 0 ∧ Q.map (fun z => late D (capTree D (two e)) z.1 z.2) true = v) := by
  have some_law : ∃ P₀, Fits (two e) P₀ := by
    refine ⟨(e.map fun z => (0, z) : PMF (ℕ × (ℕ × ℕ))), trivial, trivial, ?_⟩
    exact (PMF.map_comp _ _ _).trans (PMF.map_id e)
  rw [late_iff, capped_iff D (two e) some_law]

/-- Each full law gives tables. -/
public theorem tables_exist (D : ℕ) (e : PMF (ℕ × ℕ)) : ∃ ρ, LocalTables D (two e) ρ := by
  refine ⟨_, (localTables_iff D (two e) _).2 ⟨(e.map fun z => (0, z) : PMF (ℕ × (ℕ × ℕ))), ⟨trivial, trivial, ?_⟩, rfl⟩⟩
  exact (PMF.map_comp _ _ _).trans (PMF.map_id e)

/-- Logs that contradict each other can look fine after the cap. -/
public theorem hidden_contradiction : ∃ t : Tree, (¬ ∃ P, Fits t P) ∧ ∃ Q, Fits (capTree 1 t) Q := by
  obtain ⟨no, Q, h, -⟩ := some_law_needed
  exact ⟨clash, no, Q, h⟩

end AISafetyAtlas.Examples.Oversight.StopOrder

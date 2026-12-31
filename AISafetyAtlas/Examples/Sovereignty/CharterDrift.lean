module

public import AISafetyAtlas.Sovereignty.CharterDrift

import Mathlib.Tactic

/-!
# A hundred voters and a charter that is amended again and again

* `three_amendments` -- with 51 of 100 in favour each time, after three amendments all voters can like the first version better. `two_amendments`: after two they cannot.
* `ninety_percent` -- with 90 in favour, after two amendments at most 20 voters like the first version better, and it can be 20.
* `with_the_founding_vote` -- if each new version also has to win a vote against the first one, at most 49 voters ever like the first one better. This protects the first version only. An
  amendment that everybody liked can still be undone step by step, against everybody's wish.
* `never_voted` -- without any vote between two versions all voters can like the older one better.
-/

namespace AISafetyAtlas.Examples.Sovereignty.CharterDrift

open AISafetyAtlas.Sovereignty.CharterDrift

/-- **Three majorities of 51 can lead to a charter that nobody prefers to the first.** -/
public theorem three_amendments : ∃ r : Fin 100 → Fin 4 → ℤ, Fits (steps 4 49) r ∧ back r 0 (Fin.last 3) = 100 := (AISafetyAtlas.Sovereignty.CharterDrift.one_by_one 100 49 3).2 (by norm_num)

/-- Two cannot. -/
public theorem two_amendments : ¬ ∃ r : Fin 100 → Fin 3 → ℤ, Fits (steps 3 49) r ∧ back r 0 (Fin.last 2) = 100 := fun h => absurd ((AISafetyAtlas.Sovereignty.CharterDrift.one_by_one 100 49 2).1 h) (by norm_num)

/-- With 90 percent in favour the damage after two amendments is at most 20 voters, and it can be so many. -/
public theorem ninety_percent : (∀ r : Fin 100 → Fin 3 → ℤ, Fits (steps 3 10) r → back r 0 (Fin.last 2) ≤ 20) ∧ ∃ r : Fin 100 → Fin 3 → ℤ, Fits (steps 3 10) r ∧ back r 0 (Fin.last 2) = 20 :=
  one_by_one_max 100 10 2

/-- Votes against the version before and against the first version, with 49 dissenters allowed in each. -/
@[expose] public def guarded (m : ℕ) (s t : Fin (m + 1)) : ℕ∞ := if s = 0 ∨ t.val = s.val + 1 then 49 else ⊤

private theorem direct {m : ℕ} {t : Fin (m + 1)} (ht : 0 < t) : Chain (guarded m) 0 t 49 := by
  have := Chain.step (.start : Chain (guarded m) 0 0 0) ht
  rwa [zero_add, guarded, if_pos (.inl rfl)] at this

/-- **One more vote, between each new version and the founding one, stops the drift away from the founding one**, after any number of amendments. -/
public theorem with_the_founding_vote {m : ℕ} {r : Fin 100 → Fin (m + 1) → ℤ} (fits : Fits (guarded m) r) {t : Fin (m + 1)} (ht : 0 < t) : back r 0 t ≤ 49 := by
  exact_mod_cast drift_le fits (direct ht)

/-- So it never happens that all like the first version better. -/
public theorem founding_version_safe {m : ℕ} {t : Fin (m + 1)} (ht : 0 < t) (r : Fin 100 → Fin (m + 1) → ℤ) (fits : Fits (guarded m) r) : back r 0 t < 100 :=
  (safe_iff 100 (guarded m) 0 t).2 ⟨49, by norm_num, direct ht⟩ r fits

/-- **Without a vote nothing is excluded.** -/
public theorem never_voted : ∃ r : Fin 100 → Fin 2 → ℤ, Fits (fun _ _ => ⊤) r ∧ back r 0 1 = 100 := by
  obtain ⟨r, fits, e⟩ := drift_reached 100 (fun _ _ : Fin 2 => ⊤) 0 1
  have top : cheapest (fun _ _ : Fin 2 => ⊤) 0 1 = ⊤ := sInf_eq_top.2 fun c hc => by
    cases hc with
    | step _ _ => exact add_top _
  rw [top] at e
  exact ⟨r, fits, by rw [min_eq_left le_top] at e; exact_mod_cast e⟩

end AISafetyAtlas.Examples.Sovereignty.CharterDrift

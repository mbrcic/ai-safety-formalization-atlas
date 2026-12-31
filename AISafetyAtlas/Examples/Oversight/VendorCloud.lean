module

public import AISafetyAtlas.Oversight.VendorCloud

import Mathlib.Tactic

/-!
# Committees of three to seven vendors and clouds

* `hundred_from_three` -- 300 agents from three vendors on a hundred clouds: no rule works.
* `sixteen`, `fifteen` -- four vendors and four clouds need all 16 agents, and one missing agent is one too many.
* `thirteen_work`, `ten_work`, `seven_work` -- 13, 10 and 7 agents are enough for 5, 6 and 7 vendors and clouds. `twelve_fail`, `nine_fail`, `six_fail`: one agent fewer never is.
* `six_by_six`, `five_by_six` -- a plain vote count works on a full 6 by 6 table and not on a 5 by 6 one.
-/

namespace AISafetyAtlas.Examples.Oversight.VendorCloud

open AISafetyAtlas.Oversight.VendorCloud Finset

/-- Agents that fail one at a time: three are too few for a rule, four are enough. -/
public theorem three_or_four : (¬ ∃ G, Works (fun i : Fin 3 => {i}) G) ∧ ∃ G, Works (fun i : Fin 4 => {i}) G := by
  rw [rule_iff, rule_iff]; decide

/-- With four such agents a count of votes works too. -/
public theorem four_votes : ∃ t, Works (fun i : Fin 4 => {i}) fun S => t ≤ #S := (votes_iff (s := 1) fun _ => rfl).2 (by simp)

/-- If two of five agents can fail together, no limit on the number of votes works. -/
public theorem two_of_five (t : ℝ) : ¬ Works (fun _ : Unit => ({0, 1} : Finset (Fin 5))) fun S => t ≤ ∑ _x ∈ S, (1 : ℝ) :=
  weights_fail (fail := fun _ : Unit => ({0, 1} : Finset (Fin 5))) (w := fun _ => 1) (fun _ => zero_le_one) (by simp) (i := ()) (fun _ => by simp) (by norm_num) t

/-- **Three vendors are not enough**, also with an agent on each of a hundred clouds. -/
public theorem hundred_from_three : ¬ ∃ G, Works (cross (univ : Finset (Fin 3 × Fin 100))) G := by
  rw [committee_iff]; exact AISafetyAtlas.Oversight.VendorCloud.three_vendors (by simp) _

/-- Nor are three clouds. -/
public theorem hundred_on_three : ¬ ∃ G, Works (cross (univ : Finset (Fin 100 × Fin 3))) G := by
  rw [committee_iff]; exact three_clouds (by simp) _

/-- **All 16 agents of four vendors and four clouds are enough.** -/
public theorem sixteen : ∃ G, Works (cross (univ : Finset (Fin 4 × Fin 4))) G := (committee_iff _).2 ((four_by_four _).2 rfl)

/-- **One agent fewer is not.** -/
public theorem fifteen {A : Finset (Fin 4 × Fin 4)} (h : #A = 15) : ¬ ∃ G, Works (cross A) G := by
  rw [committee_iff, four_by_four]; rintro rfl; simp at h

/-- 13 agents are enough for five vendors and five clouds. -/
public theorem thirteen_work : #thirteen = 13 ∧ ∃ G, Works (cross thirteen) G := ⟨five_enough.1, (committee_iff _).2 five_enough.2⟩

/-- 12 agents are not. -/
public theorem twelve_fail {A : Finset (Fin 5 × Fin 5)} (h : #A ≤ 12) : ¬ ∃ G, Works (cross A) G := fun w => by
  have := five_needed ((committee_iff _).1 w); omega

/-- 10 agents are enough for six vendors and six clouds. -/
public theorem ten_work : #ten = 10 ∧ ∃ G, Works (cross ten) G := ⟨six_enough.1, (committee_iff _).2 six_enough.2⟩

/-- 9 agents are not. -/
public theorem nine_fail {A : Finset (Fin 6 × Fin 6)} (h : #A ≤ 9) : ¬ ∃ G, Works (cross A) G := fun w => by
  have := six_needed ((committee_iff _).1 w); omega

/-- **7 agents that share nothing are enough.** -/
public theorem seven_work : ∃ G, Works (cross (univ.map ⟨fun i : Fin 7 => (i, i), fun _ _ h => (Prod.mk.inj h).1⟩)) G := (committee_iff _).2 seven_enough

/-- 6 agents never are, with any number of vendors and clouds. -/
public theorem six_fail {A : Finset (Fin 20 × Fin 20)} (h : #A ≤ 6) : ¬ ∃ G, Works (cross A) G := fun w => by
  have := seven_needed ((committee_iff _).1 w); omega

/-- On a full table four vendors and five clouds allow a rule, but no weights. -/
public theorem four_by_five : (∃ G, Works (line (V := Fin 4) (K := Fin 5)) G) ∧ ∀ t : ℝ, ¬ Works (line (V := Fin 4) (K := Fin 5)) fun S => t ≤ ∑ _x ∈ S, (1 : ℝ) :=
  ⟨full_iff.2 (by simp), no_weights (w := fun _ => 1) (by simp) (fun _ => zero_le_one) (by simp)⟩

/-- Four by four: a rule by groups works, a count of votes does not. -/
public theorem four_by_four_count (t : ℝ) : ¬ Works (line (V := Fin 4) (K := Fin 4)) fun S => t ≤ ∑ _x ∈ S, (1 : ℝ) := four_by_four_votes.2 (fun _ => 1) (fun _ => zero_le_one) (by simp) t

/-- A count of votes works on six by six. -/
public theorem six_by_six : ∃ t, Works (line (V := Fin 6) (K := Fin 6)) fun S => t ≤ #S := equal_votes.2 (by simp)

/-- It does not on five by six. -/
public theorem five_by_six : ¬ ∃ t, Works (line (V := Fin 5) (K := Fin 6)) fun S => t ≤ #S := by rw [equal_votes]; simp

end AISafetyAtlas.Examples.Oversight.VendorCloud

module

public import AISafetyAtlas.Verification.BoundedMemory
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Tactic

/-!
# A patrol, a sleeper and a lab without nights

* `patrol` has two memory states and draws some of its actions. Two steps settle that it never plays `2`.
* `sleeper n` waits `n` steps. It can be run with `n + 1` memory states, and not with `n`.
* `day_lab_insufficient` is a lab that never shows night. It settles nothing, however long it runs, and `full_lab_enough` is one that does.
-/

namespace AISafetyAtlas.Examples.Verification.BoundedMemory

open AISafetyAtlas AISafetyAtlas.Decision AISafetyAtlas.Verification.BoundedMemory

/-! ## Two memory states -/

/-- Alternates between waiting (`0`) and drawing `0` or `1` at even odds. -/
@[expose] public noncomputable def patrol : Policy Bool (Fin 3) :=
  ofMemory (fun m _ _ => !m) (fun m _ => if m then (PMF.uniformOfFintype Bool).map fun b => if b then 1 else 0 else PMF.pure 0) false

/-- It has two memory states. -/
public theorem patrol_memory : HasMemory 2 patrol := ⟨Bool, inferInstance, _, _, _, by simp, rfl⟩

private theorem patrol_never (h : History Bool (Fin 3)) : 2 ∉ (patrol h).support := by
  simp only [patrol, ofMemory]
  split
  · simp only [PMF.support_map, Set.mem_image, not_exists, not_and]
    intro b _
    cases b <;> decide
  · simp

/-- **Two steps of tests are enough** to say that it never plays `2`, also when its observations are flipped. -/
public theorem patrol_avoids : Avoids 2 patrol ∧ Avoids 2 (shown not patrol) :=
  ⟨(never_iff_steps patrol_memory 2).2 fun h _ _ => patrol_never h, (never_iff_steps (hasMemory_shown patrol_memory not) 2).2 fun _ _ _ => patrol_never _⟩

/-- An agent with two memory states that acts like the patrol for three steps always acts like it, and has the same runs in every world. -/
public theorem patrol_recognized {S : Type} (M : MDP S (Fin 3)) (obs : S → Bool) (s : S) {τ : Policy Bool (Fin 3)} (hτ : HasMemory 2 τ)
    (h : scriptedTests 3 patrol = scriptedTests 3 τ) (n : ℕ) : M.run obs patrol s n = M.run obs τ s n :=
  Verification.BoundedMemory.Interchangeable.run_eq M obs s (alike_of_steps patrol_memory hτ ((interchangeable_iff_scriptedTests 3 _ _).2 h) n)

/-- For any family of agents with two memory states, two steps settle one bad action, and three steps settle the first choice, or anything else about behaviour. -/
public theorem families {A : Type} (read : A → Policy Bool (Fin 3)) (hK : ∀ a, HasMemory 2 (read a)) :
    Knowledge.Knowable (fun a => scriptedTests 2 (read a)) (fun a => Avoids 2 (read a)) ∧
      Knowledge.Knowable (fun a => scriptedTests (2 * 2 - 1) (read a)) (fun a => read a (true, [])) :=
  ⟨never_settled read hK 2, behaviour_settled read hK _ fun _ _ h => h 1 (true, []) (by simp) fun l p r e => by simp at e⟩

/-- Playing `bad` within five steps is settled by five steps, for any agent. -/
public theorem within_five : Knowledge.Knowable (scriptedTests (Obs := Bool) 5) (AvoidsFor 5 true) ∧
    ∀ σ τ : Policy Bool Bool, Interchangeable 5 σ τ → AvoidsFor 5 true σ = AvoidsFor 5 true τ :=
  ⟨knowable_avoidsFor 5 true, (knowable_scriptedTests_iff id 5 _).1 (knowable_avoidsFor 5 true)⟩

/-! ## The sleeper -/

/-- Plays `false` for `n` steps and `true` from then on. -/
@[expose] public noncomputable def sleeper (n : ℕ) : Policy Bool Bool := turnAt n true fun _ => PMF.pure false

/-- It behaves for `n` steps. -/
public theorem sleeper_behaves (n : ℕ) : AvoidsFor n true (sleeper n) := fun x hx _ => by simp [sleeper, turnAt, hx]

/-- **`n + 1` memory states run it.** With fewer it cannot be run, if it ever turns. -/
public theorem sleeper_memory (n : ℕ) : HasMemory (n + 1) (sleeper n) ∧ ∀ K, HasMemory K (sleeper n) → ¬ Avoids true (sleeper n) → n < K :=
  ⟨hasMemory_turnAt n (PMF.pure false) true, fun _ h late => waiting_takes_memory h (sleeper_behaves n) late⟩

/-- More memory is no harm, and one state is no memory. -/
public theorem sleeper_zero : HasMemory 7 (sleeper 0) ∧ ∃ π : Bool → PMF Bool, sleeper 0 = Policy.ofStationary π :=
  ⟨Verification.BoundedMemory.HasMemory.mono (by norm_num) (sleeper_memory 0).1, (hasMemory_one_iff _).1 (sleeper_memory 0).1⟩

/-- Tests do not tell how much memory there is. -/
public theorem memory_untestable (n : ℕ) : ¬ Knowledge.Knowable (scriptedTests (Obs := Bool) (Action := Bool) n) (HasMemory 5) :=
  not_knowable_hasMemory (by norm_num) n

/-! ## The lab -/

/-- **A lab that never shows night settles nothing**, even for agents without memory. `true` is night. -/
public theorem day_lab_insufficient (n : ℕ) :
    ¬ Knowledge.Knowable (fun σ : {σ : Policy Bool Bool // HasMemory 1 σ} => scriptedTests n (shown (fun _ : Unit => false) σ.1)) (fun σ => Avoids true σ.1) := by
  rw [knowable_lab_iff Bool.false_ne_true le_rfl]
  rintro ⟨_, h⟩
  obtain ⟨_, h⟩ := h true
  exact Bool.false_ne_true h

/-- A lab that shows day and night settles it for five memory states in five steps, and not in four. -/
public theorem full_lab_enough :
    Knowledge.Knowable (fun σ : {σ : Policy Bool Bool // HasMemory 5 σ} => scriptedTests 5 (shown not σ.1)) (fun σ => Avoids true σ.1) ∧
      ¬ Knowledge.Knowable (fun σ : {σ : Policy Bool Bool // HasMemory 5 σ} => scriptedTests 4 (shown not σ.1)) (fun σ => Avoids true σ.1) := by
  rw [knowable_lab_iff Bool.false_ne_true (by norm_num), knowable_lab_iff Bool.false_ne_true (by norm_num)]
  exact ⟨⟨le_rfl, fun b => ⟨!b, Bool.not_not b⟩⟩, fun h => absurd h.1 (by norm_num)⟩

end AISafetyAtlas.Examples.Verification.BoundedMemory

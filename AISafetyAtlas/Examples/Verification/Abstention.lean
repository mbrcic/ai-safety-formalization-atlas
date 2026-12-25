module

public import AISafetyAtlas.Verification.Abstention

/-!
# Two verifiers for "answers on input 0"

The specification is that the agent returns something on input `0`. It is not trivial
(`answers_nontrivial`).

* `runForever` runs the agent and says "yes" if it stops. It may run forever itself. It is never
  wrong and gives a verdict on every agent that meets the specification, so
  `infinite_silent_idle` cannot be extended to all behaviors for verifiers that may run forever
  (`runForever_speaks`). On agents that do nothing it is silent (`runForever_silent`).
* `runFor k` runs the agent for `k` steps and otherwise says "don't know". It always stops, so there
  are infinitely many agents that do meet the specification, and behave like any given one, on which
  it says "don't know" (`runFor_abstains`). A larger `k` does not change that.
-/

open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace AISafetyAtlas.Examples.Verification.Abstention

open AISafetyAtlas.Verification.AgentBehavior

/-- The agent returns something on input `0`. -/
@[expose] public def answers : SafetySpec := {f | (f 0).Dom}

private theorem satisfies_answers (a : Agent) : Satisfies answers a ↔ (eval a 0).Dom :=
  satisfies_iff _ _

private theorem exists_idle : ∃ a : Agent, Idle a := by
  obtain ⟨a, ha⟩ := exists_code.1 (Partrec.none : Partrec fun _ : ℕ => (Part.none : Part ℕ))
  exact ⟨a, show eval a = _ by simpa using ha⟩

/-- Some agents answer on input `0` and some do not. -/
public theorem answers_nontrivial : SpecNontrivial answers := by
  obtain ⟨a, ha⟩ := exists_idle
  refine ⟨⟨Code.zero, ?_⟩, ⟨a, fun h => ?_⟩⟩
  · exact (show (eval Code.zero 0).Dom from trivial)
  · have : (eval a 0).Dom := h
    rw [show eval a = _ from ha] at this
    exact this

/-- Run the agent on `0`, and say "yes" if it stops. -/
@[expose] public def runForever : Agent →. Bool := fun a => (eval a 0).map fun _ => true

/-- `runForever` is a computation. -/
public theorem partrec_runForever : Partrec runForever :=
  (eval_part.comp Computable.id (Computable.const 0)).map (Computable.const true).to₂

/-- `runForever` is never wrong. -/
public theorem sound_runForever : SoundVerifier answers runForever := fun a => by
  rw [satisfies_answers]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, hn, _⟩ := (Part.mem_map_iff _).1 h
    exact Part.dom_iff_mem.2 ⟨n, hn⟩
  · obtain ⟨n, _, hn⟩ := (Part.mem_map_iff _).1 h
    exact absurd hn (by decide)

/-- `runForever` gives a verdict on every agent that meets the specification. -/
public theorem runForever_speaks (a : Agent) (h : Satisfies answers a) : (runForever a).Dom :=
  (satisfies_answers a).1 h

/-- `runForever` is silent on infinitely many agents that do nothing. -/
public theorem runForever_silent : {a | Idle a ∧ ¬ (runForever a).Dom}.Infinite :=
  infinite_silent_idle answers answers_nontrivial partrec_runForever sound_runForever

/-- Run the agent on `0` for `k` steps; say "yes" if it stops, and "don't know" otherwise. -/
@[expose] public def runFor (k : ℕ) (a : Agent) : Option Bool := (evaln k a 0).map fun _ => true

/-- `runFor k` always stops. -/
public theorem computable_runFor (k : ℕ) : Computable (runFor k) :=
  Computable.option_map (primrec_evaln.to_comp.comp
    (((Computable.const k).pair Computable.id).pair (Computable.const 0)))
    (Computable.const true).to₂

/-- `runFor k` is never wrong. -/
public theorem sound_runFor (k : ℕ) (a : Agent) :
    (runFor k a = some true → Satisfies answers a) ∧
      (runFor k a = some false → ¬ Satisfies answers a) := by
  rw [satisfies_answers]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, hn, _⟩ := Option.map_eq_some_iff.1 h
    exact Part.dom_iff_mem.2 ⟨n, evaln_sound hn⟩
  · obtain ⟨n, _, hn⟩ := Option.map_eq_some_iff.1 h
    exact absurd hn (by decide)

/-- Whatever the number of steps, `runFor k` says "don't know" on infinitely many agents that behave
exactly like `c`, for every agent `c`. -/
public theorem runFor_abstains (k : ℕ) (c : Agent) :
    {a | eval a = eval c ∧ runFor k a = none}.Infinite :=
  infinite_abstain_like answers answers_nontrivial (computable_runFor k) (sound_runFor k) c

end AISafetyAtlas.Examples.Verification.Abstention

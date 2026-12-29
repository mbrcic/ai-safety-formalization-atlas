module

public import AISafetyAtlas.Decision.MDP

/-!
# Tests that follow a script

A script is a list of observations that is fixed beforehand. The world reads it out and ignores what the agent does.
`scriptedTests n σ script` is the distribution of what is on the record after `n` steps.
`AISafetyAtlas.Verification.TestLength` says how much such a test can tell.
-/

namespace AISafetyAtlas.Decision

universe v w

variable {Action : Type v} {Obs : Type w}

/-- The clock a script runs on: every action advances it by one. -/
@[expose] public noncomputable def scriptClock (Action : Type v) : MDP ℕ Action :=
  MDP.ofDet fun k _ => k + 1

/--
**The `n`-step scripted tests of an agent**: for each script, the distribution of
transcripts it gives when the world reads the script out and ignores the agent.
-/
@[expose] public noncomputable def scriptedTests (n : ℕ) (σ : Policy Obs Action) :
    (ℕ → Obs) → PMF (History Obs Action) :=
  fun script => (scriptClock Action).historyUpTo script σ 0 n

end AISafetyAtlas.Decision

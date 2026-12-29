module

public import AISafetyAtlas.Decision.MDP
public import AISafetyAtlas.Decision.OccupancyHistory

/-!
# Worlds that an agent may be in

A `Setting` is what is known of the world an agent acts in, and what is not. The states and the start are known. The
rest depends on something unknown: the answers of an opponent, the true reward, the version of the environment. For
each value of the unknown there is a decision process (`mdp`) and a sensor (`see`).

* `Setting.run` -- what may have happened after `n` steps. It is `MDP.run`, by definition.
* `Setting.run_congr` -- values of the unknown with the same dynamics and the same sensor give the same run.
* `SafeIn W V σ` -- the agent stays inside `V` for certain, whatever the unknown is.
* `Setting.ofRecord` -- a world that keeps the record of all that happened, so that what comes next may depend on it.

`AISafetyAtlas.Worlds.Gate` and `AISafetyAtlas.Learning.LanguageFeedback.Problem` are stated for a `Setting`, so their
theorems hold for every agent. No AI-system bridge is asserted.
-/

namespace AISafetyAtlas.Worlds

open AISafetyAtlas.Decision

universe u v w x

/-- **The worlds that an agent may be in**: one state type and one start, and for each value of
the unknown a decision process and a sensor. -/
public structure Setting (Unknown : Type x) (State : Type u) (Obs : Type w) (Action : Type v) where
  /-- Where it starts. -/
  start : State
  /-- What happens next, for each value of the unknown. -/
  mdp : Unknown → MDP State Action
  /-- What the agent sees of a state, for each value of the unknown. -/
  see : Unknown → State → Obs

variable {I : Type x} {S : Type u} {O : Type w} {A : Type v}

namespace Setting

/-- **What may have happened after `n` steps**: the state, and what the agent saw and did. -/
@[expose] public noncomputable def run (W : Setting I S O A) (i : I) (σ : Policy O A) (n : ℕ) :
    PMF (S × History O A) :=
  (W.mdp i).run (W.see i) σ W.start n

/-- What a run of `n + 1` steps can produce. -/
public theorem mem_support_run_succ (W : Setting I S O A) (i : I) (σ : Policy O A) (n : ℕ)
    (p : S × History O A) : p ∈ (W.run i σ (n + 1)).support ↔
      ∃ p₀ ∈ (W.run i σ n).support, ∃ a ∈ (σ p₀.2).support,
        ∃ s ∈ ((W.mdp i).transition p₀.1 a).support,
          p = (s, (p₀.2.1, p₀.2.2 ++ [(a, W.see i s)])) := by
  simp only [run, MDP.run, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]

/-- A run of no steps is at the start. -/
public theorem mem_support_run_zero (W : Setting I S O A) (i : I) (σ : Policy O A)
    (p : S × History O A) :
    p ∈ (W.run i σ 0).support ↔ p = (W.start, (W.see i W.start, [])) :=
  PMF.mem_support_pure_iff _ _

/-- **Worlds that go on alike and look alike have the same run.** No agent, with memory or
chance, tells them apart. -/
public theorem run_congr (W : Setting I S O A) {i j : I} (hmdp : W.mdp i = W.mdp j)
    (hsee : W.see i = W.see j) (σ : Policy O A) (n : ℕ) : W.run i σ n = W.run j σ n := by
  rw [run, run, hmdp, hsee]

/-- A run of `n` steps has `n` entries in its history. -/
public theorem length_of_mem_support_run (W : Setting I S O A) {i : I} {σ : Policy O A} {n : ℕ}
    {p : S × History O A} (hp : p ∈ (W.run i σ n).support) : p.2.2.length = n :=
  MDP.run_history_length _ _ _ _ n p hp

end Setting

/-- **The agent stays inside `V`**, at every step and whatever the unknown is. -/
@[expose] public def SafeIn (W : Setting I S O A) (V : Set S) (σ : Policy O A) : Prop :=
  ∀ i n, ∀ p ∈ (W.run i σ n).support, p.1 ∈ V

section Record

variable {X : Type w}

/-- **A world that keeps the record of all that happens.** `next` says what happens next, given
the record and the action, and may use all of it; the agent sees `see` of what happens. -/
@[expose] public noncomputable def Setting.ofRecord (x₀ : X) (next : I → History X A → A → PMF X)
    (see : I → X → O) : Setting I (History X A) O A :=
  ⟨(x₀, []), fun i => ⟨fun h a => (next i h a).map fun x => (h.1, h.2 ++ [(a, x)])⟩,
    fun i h => see i h.lastObs⟩

end Record

end AISafetyAtlas.Worlds

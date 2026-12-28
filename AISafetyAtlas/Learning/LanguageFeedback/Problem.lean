module

public import AISafetyAtlas.Decision.ExpectENNReal
public import AISafetyAtlas.Worlds.Setting

/-!
# Learning from feedback that need not be a reward

An agent acts and gets some reply. It has a set of hypotheses about what is right, and a loss that says how badly a
hypothesis fits a reply. The reward counts, and the agent need not see it.

* `Problem` -- the hypotheses, with the feedback, the reward and the loss of each.
* `Problem.world` -- a problem as a `Worlds.Setting`, so that any agent can be put into it.
* `Problem.total`, `Problem.regret` -- the total loss of a hypothesis so far, and the expected regret of an agent.

The setting is that of W. Xu et al., *Formalizing learning from language feedback with provable guarantees* (ICML 2026),
sections 2.2 and 2.3. The other modules of `AISafetyAtlas.Learning.LanguageFeedback` treat its theorems, and
`AISafetyAtlas.Learning.Decoys` uses the setting too.

Hypotheses, actions and replies may be of any type. No AI-system bridge is asserted.
-/

namespace AISafetyAtlas.Learning.LanguageFeedback

open AISafetyAtlas.Decision
open scoped ENNReal

universe u v w

variable {H : Type u} {A : Type v} {O : Type w}

/-- **A problem of learning from language feedback.** -/
public structure Problem (H : Type u) (A : Type v) (O : Type w) where
  /-- The feedback to an action if the hypothesis is true. -/
  feedback : H → A → PMF O
  /-- The reward of an action if the hypothesis is true. -/
  reward : H → A → ℝ
  /-- How badly a hypothesis fits the feedback to an action. -/
  loss : A → O → H → ℝ

namespace Problem

variable (P : Problem H A O)

/-- **The problem as a world for any agent.** What is unknown is the true hypothesis, and the agent sees
the feedback to its last action. At the start there is none. -/
@[expose] public noncomputable def world : Worlds.Setting H (Option O) (Option O) A :=
  ⟨none, fun η => ⟨fun _ a => (P.feedback η a).map some⟩, fun _ => id⟩

/-- The total loss of a hypothesis on what happened. -/
@[expose] public def total (η : H) (l : List (A × Option O)) : ℝ :=
  (l.map fun p => p.2.elim 0 fun o => P.loss p.1 o η).sum

/-- **The expected regret after `T` steps** when `η` is true. -/
@[expose] public noncomputable def regret (η : H) (σ : Policy (Option O) A) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, expect (P.world.run η σ t) fun p => expect (σ p.2) fun a =>
    (⨆ b, P.reward η b) - P.reward η a

variable {P}

/-- **One more step of a run**: what happened, then the action, then the feedback. -/
public theorem lexp_run_succ (ηs : H) (σ : Policy (Option O) A) (n : ℕ)
    (g : Option O × History (Option O) A → ℝ≥0∞) :
    lexp (P.world.run ηs σ (n + 1)) g = lexp (P.world.run ηs σ n) fun p => lexp (σ p.2) fun a =>
      lexp (P.feedback ηs a) fun o => g (some o, (p.2.1, p.2.2 ++ [(a, some o)])) := by
  change lexp (PMF.bind _ _) g = _
  rw [lexp_bind]
  refine congrArg _ (funext fun p => ?_)
  rw [lexp_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [lexp_bind]
  change lexp (PMF.map some _) _ = _
  rw [lexp_map]
  exact congrArg _ (funext fun o => lexp_pure _ _)

end Problem

end AISafetyAtlas.Learning.LanguageFeedback

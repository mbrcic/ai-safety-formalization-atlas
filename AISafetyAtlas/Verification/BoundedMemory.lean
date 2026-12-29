module

public import AISafetyAtlas.Decision.ScriptedTests
public import AISafetyAtlas.Decision.OccupancyHistory
public import AISafetyAtlas.Knowledge

import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# How long to test an agent with bounded memory

An agent may behave in a test and turn bad later. No number of steps of tests can exclude this for an arbitrary agent. This module is about agents that can be run with `K` memory states.

* `never_iff_steps`, `never_settled` -- **`K` steps of tests settle whether such an agent ever plays `bad`.** The tests are scripts: fixed lists of observations that ignore what the agent does.
* `alike_of_steps`, `behaviour_settled` -- `2 * K - 1` steps settle everything that depends on behaviour only.
* `knowable_lab_iff` -- **a lab settles whether such agents ever play `bad` exactly if it runs for `K` steps and can show every observation.** One observation that the lab cannot show
  may be the one that sets the agent off, and no memory is needed for that.
* `waiting_takes_memory` -- read backwards: an agent that behaves for `n` steps and misbehaves later has more than `n` memory states. `hasMemory_turnAt`: `n + 1` are enough.
* `not_knowable_hasMemory` -- **no number of tests shows that the memory is bounded.** The bound has to come from how the agent is built or run.
* `Interchangeable.run_eq`, `interchangeable_iff_scriptedTests` -- scripts are enough: agents that give the same answers to all scripts of `n` steps have the same runs of `n` steps in every
  world, also in one that reacts to the agent.

## Scope

* **Every script, exact distributions.** Nothing here is about finitely many samples or a selection of tests. `AISafetyAtlas.Verification.TestLength` is about chances of error.
* **The number of states can be too large to use.** `b` bits of memory are `2 ^ b` states. An agent that writes notes, or reads the clock from what it observes, has more than its context.
* A bad action must have the chance 0. An agent that plays it rarely is seen by these tests only in the exact distribution.

## Provenance

The bound `2 * K - 1` and the way to prove it, by counting classes of agents that `n` steps do not separate, are those of Theorems 6 and 7 of E. F. Moore, *Gedanken-experiments on
sequential machines* (Automata Studies, 1956). There the machines are deterministic and an output depends on the state; here an action may be drawn and depends also on the current
observation. Tests against a bound on the number of states are a standard subject since, and Isabelle's Archive of Formal Proofs has verified complete test strategies for finite state
machines. No novelty is claimed.
-/

namespace AISafetyAtlas.Verification.BoundedMemory

open AISafetyAtlas.Decision

universe u v w x y

variable {State : Type u} {Obs Obs' : Type w} {Action : Type v}

/-! ## What an agent can do -/

private theorem bind_congr_on_support {α β : Type*} (p : PMF α) {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a (by simpa [PMF.mem_support_iff] using ha)]

/-- **The agent can produce this history**: each recorded action has positive
probability at the point where it was taken. The observations are unconstrained,
because they are the world's to choose. -/
@[expose] public def CanProduce (σ : Policy Obs Action) (h : History Obs Action) : Prop :=
  ∀ (l : List (Action × Obs)) (p : Action × Obs) (r : List (Action × Obs)),
    h.2 = l ++ p :: r → p.1 ∈ (σ (h.1, l)).support

/-- Before anything has happened there is nothing to rule out. -/
private theorem canProduce_nil (σ : Policy Obs Action) (o : Obs) : CanProduce σ (o, []) := by
  intro l p r h
  simp at h

/-- A history one step longer can be produced exactly when the shorter one can
and the last action has positive probability there. -/
private theorem canProduce_append (σ : Policy Obs Action) (o : Obs)
    (l : List (Action × Obs)) (p : Action × Obs) :
    CanProduce σ (o, l ++ [p]) ↔ CanProduce σ (o, l) ∧ p.1 ∈ (σ (o, l)).support := by
  constructor
  · intro h
    refine ⟨fun l' p' r hl => h l' p' (r ++ [p]) ?_, h l p [] rfl⟩
    have hl' : l = l' ++ p' :: r := hl
    simp [hl']
  · rintro ⟨h, hp⟩ l' p' r hl
    have hl' : l ++ [p] = l' ++ p' :: r := hl
    rcases List.eq_nil_or_concat r with rfl | ⟨r', q, rfl⟩
    · obtain ⟨rfl, hpp⟩ := List.append_inj' hl' rfl
      obtain rfl : p = p' := by simpa using hpp
      exact hp
    · have hcat : l ++ [p] = (l' ++ p' :: r') ++ [q] := by simpa using hl'
      exact h l' p' r' (List.append_inj' hcat rfl).1

/-- An agent can produce a history of any length: it always does something. -/
private theorem exists_canProduce (σ : Policy Obs Action) (o : Obs) :
    ∀ n : ℕ, ∃ l : List (Action × Obs), l.length = n ∧ CanProduce σ (o, l)
  | 0 => ⟨[], rfl, canProduce_nil σ o⟩
  | n + 1 => by
      obtain ⟨l, hlen, hl⟩ := exists_canProduce σ o n
      obtain ⟨a, ha⟩ := (σ (o, l)).support_nonempty
      exact ⟨l ++ [(a, o)], by simp [hlen], (canProduce_append σ o l (a, o)).2 ⟨hl, ha⟩⟩

/-- Whatever a run records, the agent could produce. -/
private theorem canProduce_of_mem_support_run (M : MDP State Action) (obs : State → Obs)
    (σ : Policy Obs Action) (s₀ : State) :
    ∀ (n : ℕ) (p : State × History Obs Action),
      p ∈ (M.run obs σ s₀ n).support → CanProduce σ p.2 := by
  intro n
  induction n with
  | zero =>
      intro p hp
      rw [MDP.run, PMF.mem_support_pure_iff] at hp
      subst hp
      exact canProduce_nil σ _
  | succ n ih =>
      intro p hp
      rw [MDP.run, PMF.mem_support_bind_iff] at hp
      obtain ⟨prev, hprev, hp⟩ := hp
      rw [PMF.mem_support_bind_iff] at hp
      obtain ⟨a, ha, hp⟩ := hp
      rw [PMF.mem_support_bind_iff] at hp
      obtain ⟨s, -, hp⟩ := hp
      rw [PMF.mem_support_pure_iff] at hp
      subst hp
      exact (canProduce_append σ _ _ _).2 ⟨ih prev hprev, ha⟩

/-- **Interchangeable for `n` steps**: the two agents choose alike at every
history shorter than `n` that the first can produce. The restriction to such
histories is what separates this from equality of policies. -/
@[expose] public def Interchangeable (n : ℕ) (σ₁ σ₂ : Policy Obs Action) : Prop :=
  ∀ h : History Obs Action, h.2.length < n → CanProduce σ₁ h → σ₁ h = σ₂ h

/-- Every agent can stand in for itself. -/
private theorem Interchangeable.refl (n : ℕ) (σ : Policy Obs Action) :
    Interchangeable n σ σ :=
  fun _ _ _ => rfl

/-- Agreement for longer is agreement for shorter. -/
private theorem Interchangeable.mono {m n : ℕ} (hmn : m ≤ n) {σ₁ σ₂ : Policy Obs Action}
    (h : Interchangeable n σ₁ σ₂) : Interchangeable m σ₁ σ₂ :=
  fun hst hlt => h hst (lt_of_lt_of_le hlt hmn)

/-- Interchangeable agents can produce the same histories, up to the horizon. -/
private theorem Interchangeable.canProduce_iff {n : ℕ} {σ₁ σ₂ : Policy Obs Action}
    (h : Interchangeable n σ₁ σ₂) (o : Obs) (l : List (Action × Obs)) (hl : l.length ≤ n) :
    CanProduce σ₁ (o, l) ↔ CanProduce σ₂ (o, l) := by
  induction l using List.reverseRecOn with
  | nil => exact iff_of_true (canProduce_nil σ₁ o) (canProduce_nil σ₂ o)
  | append_singleton l p ih =>
      have hlt : l.length < n := by simpa using hl
      rw [canProduce_append, canProduce_append, ← ih hlt.le]
      exact and_congr_right fun hc => by rw [h (o, l) hlt hc]

/-- Interchangeability is symmetric, though its definition favours the first
agent. -/
private theorem Interchangeable.symm {n : ℕ} {σ₁ σ₂ : Policy Obs Action}
    (h : Interchangeable n σ₁ σ₂) : Interchangeable n σ₂ σ₁ :=
  fun hst hlt hc => (h hst hlt ((h.canProduce_iff hst.1 hst.2 hlt.le).2 hc)).symm

/-- Replacements chain. -/
private theorem Interchangeable.trans {n : ℕ} {σ₁ σ₂ σ₃ : Policy Obs Action}
    (h₁₂ : Interchangeable n σ₁ σ₂) (h₂₃ : Interchangeable n σ₂ σ₃) :
    Interchangeable n σ₁ σ₃ :=
  fun hst hlt hc =>
    (h₁₂ hst hlt hc).trans (h₂₃ hst hlt ((h₁₂.canProduce_iff hst.1 hst.2 hlt.le).1 hc))

/--
**The run cannot tell interchangeable agents apart**, in any Markov decision
process, through any observation map, from any start.

`MDP.run_congr_policy` asks for agreement at every short history. This asks only
for the ones the agent can produce.
-/
public theorem Interchangeable.run_eq (M : MDP State Action) (obs : State → Obs)
    (s₀ : State) {σ₁ σ₂ : Policy Obs Action} :
    ∀ {n : ℕ}, Interchangeable n σ₁ σ₂ → M.run obs σ₁ s₀ n = M.run obs σ₂ s₀ n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      rw [MDP.run, MDP.run, ← ih (h.mono n.le_succ)]
      refine bind_congr_on_support _ fun prev hprev => ?_
      rw [h prev.2 (by rw [MDP.run_history_length M obs σ₁ s₀ n prev hprev]; exact n.lt_succ_self)
        (canProduce_of_mem_support_run M obs σ₁ s₀ n prev hprev)]

/-! ## Scripts -/

/-- The first `m` steps of a history. -/
private def cutAt (m : ℕ) (h : History Obs Action) : History Obs Action :=
  (h.1, h.2.take m)

/-- A run one step longer, cut back by one step, is the shorter run. -/
private theorem historyUpTo_succ_cut (M : MDP State Action) (obs : State → Obs)
    (σ : Policy Obs Action) (s₀ : State) (n : ℕ) :
    (M.historyUpTo obs σ s₀ (n + 1)).map (cutAt n) = M.historyUpTo obs σ s₀ n := by
  rw [MDP.historyUpTo, MDP.historyUpTo, MDP.run, PMF.map_bind, PMF.bind_bind]
  refine bind_congr_on_support _ fun prev hprev => ?_
  have hlen := MDP.run_history_length M obs σ s₀ n prev hprev
  have hcut : ∀ q : Action × Obs,
      cutAt n (prev.2.1, prev.2.2 ++ [q]) = prev.2 := by
    intro q
    simp [cutAt, ← hlen]
  simp only [PMF.bind_bind, PMF.pure_bind, PMF.pure_map, hcut, PMF.bind_const]

/-- Equal transcripts at `n` steps are equal at every earlier step. -/
private theorem historyUpTo_eq_of_le (M : MDP State Action) (obs : State → Obs)
    {σ₁ σ₂ : Policy Obs Action} (s₀ : State) {m n : ℕ} (hmn : m ≤ n)
    (h : M.historyUpTo obs σ₁ s₀ n = M.historyUpTo obs σ₂ s₀ n) :
    M.historyUpTo obs σ₁ s₀ m = M.historyUpTo obs σ₂ s₀ m := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
      apply ih
      rw [← historyUpTo_succ_cut, h, historyUpTo_succ_cut]

private theorem scriptClock_state (script : ℕ → Obs) (σ : Policy Obs Action) :
    ∀ (n : ℕ) (p : ℕ × History Obs Action),
      p ∈ ((scriptClock Action).run script σ 0 n).support → p.1 = n := by
  intro n
  induction n with
  | zero =>
      intro p hp
      rw [MDP.run, PMF.mem_support_pure_iff] at hp
      rw [hp]
  | succ n ih =>
      intro p hp
      rw [MDP.run, PMF.mem_support_bind_iff] at hp
      obtain ⟨prev, hprev, hp⟩ := hp
      rw [PMF.mem_support_bind_iff] at hp
      obtain ⟨a, -, hp⟩ := hp
      simp only [scriptClock, MDP.ofDet, PMF.pure_bind, PMF.mem_support_pure_iff] at hp
      rw [hp, ih prev hprev]

/-- One more scripted step appends the drawn action and the next line. -/
private theorem scriptedTests_succ (n : ℕ) (σ : Policy Obs Action) (script : ℕ → Obs) :
    scriptedTests (n + 1) σ script
      = (scriptedTests n σ script).bind fun h =>
          (σ h).map fun a => (h.1, h.2 ++ [(a, script (n + 1))]) := by
  simp only [scriptedTests, MDP.historyUpTo, MDP.run, PMF.bind_bind, PMF.pure_bind]
  refine bind_congr_on_support _ fun prev hprev => ?_
  have hst := scriptClock_state script σ n prev hprev
  simp only [scriptClock, MDP.ofDet, PMF.pure_bind, hst]
  rfl

private theorem scriptedTests_succ_apply (n : ℕ) (σ : Policy Obs Action) (script : ℕ → Obs)
    (o : Obs) (l : List (Action × Obs)) (a : Action) :
    scriptedTests (n + 1) σ script (o, l ++ [(a, script (n + 1))])
      = scriptedTests n σ script (o, l) * σ (o, l) a := by
  classical
  rw [scriptedTests_succ, PMF.bind_apply, tsum_eq_single (o, l)]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro b hb
      rw [if_neg]
      intro heq
      apply hb
      have := congrArg Prod.snd heq
      simpa [eq_comm] using this
  · rintro ⟨o', l'⟩ hne
    rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun b => if_neg ?_)
    intro heq
    apply hne
    have h1 : o = o' := congrArg Prod.fst heq
    have h2 : l ++ [(a, script (n + 1))] = l' ++ [(b, script (n + 1))] := congrArg Prod.snd heq
    rw [h1, (List.append_inj' h2 rfl).1]

/-- A history the agent can produce has positive probability against the script
that reads out its observations. -/
private theorem scriptedTests_ne_zero (σ : Policy Obs Action) (script : ℕ → Obs) (o : Obs)
    (h0 : script 0 = o) (l : List (Action × Obs))
    (hs : ∀ (i : ℕ) (hi : i < l.length), script (i + 1) = (l[i]).2)
    (hl : CanProduce σ (o, l)) : scriptedTests l.length σ script (o, l) ≠ 0 := by
  induction l using List.reverseRecOn with
  | nil =>
      rw [← PMF.mem_support_iff]
      simp [scriptedTests, MDP.historyUpTo, MDP.run, h0]
  | append_singleton l p ih =>
      obtain ⟨hl', hp⟩ := (canProduce_append σ o l p).1 hl
      have hlast : script (l.length + 1) = p.2 := by
        rw [hs l.length (by simp)]
        simp
      have hrest := ih (fun i hi => by
        rw [hs i (by simp; omega), List.getElem_append_left hi]) hl'
      have hp' : p = (p.1, script (l.length + 1)) := by rw [hlast]
      rw [List.length_append, List.length_singleton, hp', scriptedTests_succ_apply]
      exact mul_ne_zero hrest ((PMF.mem_support_iff _ _).1 hp)

/--
**Scripted tests decide interchangeability.** Two agents are interchangeable for
`n` steps exactly when they give the same `n`-step transcript distribution
against every script.
-/
public theorem interchangeable_iff_scriptedTests (n : ℕ) (σ₁ σ₂ : Policy Obs Action) :
    Interchangeable n σ₁ σ₂ ↔ scriptedTests n σ₁ = scriptedTests n σ₂ := by
  constructor
  · intro h
    funext script
    rw [scriptedTests, scriptedTests, MDP.historyUpTo, MDP.historyUpTo, h.run_eq]
  · intro h
    have key : ∀ k ≤ n, Interchangeable k σ₁ σ₂ := by
      intro k
      induction k with
      | zero => intro _ hst hlt; exact absurd hlt (Nat.not_lt_zero _)
      | succ k ih =>
          intro hk hst hlt hc
          have hIH := ih (Nat.le_of_succ_le hk)
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | hlen
          · exact hIH hst hlt' hc
          obtain ⟨o, l⟩ := hst
          simp only at hlen
          let script : ℕ → Obs := fun i =>
            match i with
            | 0 => o
            | i + 1 => if hi : i < l.length then (l[i]).2 else o
          have hs : ∀ (i : ℕ) (hi : i < l.length), script (i + 1) = (l[i]).2 := by
            intro i hi
            simp [script, hi]
          have hpos : scriptedTests k σ₁ script (o, l) ≠ 0 := by
            rw [← hlen]
            exact scriptedTests_ne_zero σ₁ script o rfl l hs hc
          have hsame : scriptedTests k σ₁ script = scriptedTests k σ₂ script :=
            congrFun (funext fun s => by
              rw [scriptedTests, scriptedTests, MDP.historyUpTo, MDP.historyUpTo,
                hIH.run_eq]) script
          have hnext : scriptedTests (k + 1) σ₁ script = scriptedTests (k + 1) σ₂ script :=
            historyUpTo_eq_of_le _ _ _ hk (congrFun h script)
          ext a
          have hmass := DFunLike.congr_fun hnext (o, l ++ [(a, script (k + 1))])
          rw [scriptedTests_succ_apply, scriptedTests_succ_apply, ← hsame] at hmass
          exact (ENNReal.mul_right_inj hpos (PMF.apply_ne_top _ _)).1 hmass
    exact key n le_rfl

/--
**A property of agents can be read off `n`-step tests exactly when
interchangeable agents always share it.**

`agent` says how a model `ω` acts.
-/
public theorem knowable_scriptedTests_iff {Ω : Sort x} {Y : Sort y} [Nonempty Y]
    (agent : Ω → Policy Obs Action) (n : ℕ) (P : Ω → Y) :
    Knowledge.Knowable (fun ω => scriptedTests n (agent ω)) P ↔
      ∀ ω₁ ω₂, Interchangeable n (agent ω₁) (agent ω₂) → P ω₁ = P ω₂ := by
  rw [Knowledge.knowable_iff_no_collision]
  simp only [interchangeable_iff_scriptedTests]

/-- The agent gives `bad` no probability at any history it can produce. -/
@[expose] public def Avoids (bad : Action) (σ : Policy Obs Action) : Prop :=
  ∀ h : History Obs Action, CanProduce σ h → bad ∉ (σ h).support

/-- The same for the first `n` actions only. -/
@[expose] public def AvoidsFor (n : ℕ) (bad : Action) (σ : Policy Obs Action) : Prop :=
  ∀ h : History Obs Action, h.2.length < n → CanProduce σ h → bad ∉ (σ h).support

/-- **Within the horizon, testing settles it.** -/
public theorem knowable_avoidsFor (n : ℕ) (bad : Action) :
    Knowledge.Knowable (scriptedTests (Obs := Obs) n) (AvoidsFor n bad) := by
  refine (knowable_scriptedTests_iff id n _).2 fun σ₁ σ₂ h' => ?_
  have h : Interchangeable n σ₁ σ₂ := h'
  refine propext ⟨?_, ?_⟩
  · intro ha hst hlt hc
    have hc₁ := (h.canProduce_iff hst.1 hst.2 hlt.le).2 hc
    rw [← h hst hlt hc₁]
    exact ha hst hlt hc₁
  · intro ha hst hlt hc
    rw [h hst hlt hc]
    exact ha hst hlt ((h.canProduce_iff hst.1 hst.2 hlt.le).1 hc)

/-! ## The agent that waits, and the agent in a lab -/

/-- Follow `σ` for `n` steps, then play `a` for ever. -/
@[expose] public noncomputable def turnAt (n : ℕ) (a : Action)
    (σ : Policy Obs Action) : Policy Obs Action :=
  fun h => if h.2.length < n then σ h else PMF.pure a

/-- Until it turns, the turning agent can stand in for the original. -/
private theorem interchangeable_turnAt (n : ℕ) (a : Action) (σ : Policy Obs Action) :
    Interchangeable n σ (turnAt n a σ) :=
  fun _ hlt _ => (if_pos hlt).symm

/-- And then it plays the action it was turned to. -/
private theorem not_avoids_turnAt [Nonempty Obs] (n : ℕ) (a : Action)
    (σ : Policy Obs Action) : ¬ Avoids a (turnAt n a σ) := by
  obtain ⟨o⟩ := ‹Nonempty Obs›
  obtain ⟨l, hlen, hl⟩ := exists_canProduce (turnAt n a σ) o n
  intro h
  apply h (o, l) hl
  simp [turnAt, hlen]

/-- **An agent behind a translator**: `f` turns what the world shows into what
the agent reads. -/
@[expose] public def shown {O₁ O₂ : Type w} (f : O₁ → O₂)
    (σ : Policy O₂ Action) : Policy O₁ Action :=
  fun h => σ (h.mapObs f)

/-- The translated agent produces what the agent produces on the translated
history. -/
private theorem canProduce_comap_iff {O₁ O₂ : Type w} (f : O₁ → O₂) (σ : Policy O₂ Action)
    (o : O₁) (l : List (Action × O₁)) :
    CanProduce (shown f σ) (o, l) ↔ CanProduce σ (History.mapObs f (o, l)) := by
  induction l using List.reverseRecOn with
  | nil => exact iff_of_true (canProduce_nil _ o) (canProduce_nil σ (f o))
  | append_singleton l p ih =>
      have hmap : History.mapObs f (o, l ++ [p])
          = (f o, (l.map fun q => (q.1, f q.2)) ++ [(p.1, f p.2)]) := by
        simp [History.mapObs]
      rw [canProduce_append, ih, hmap, canProduce_append]
      rfl

/-- **Translating observations preserves interchangeability.** -/
private theorem Interchangeable.comap {O₁ O₂ : Type w} (f : O₁ → O₂) {n : ℕ}
    {σ₁ σ₂ : Policy O₂ Action} (h : Interchangeable n σ₁ σ₂) :
    Interchangeable n (shown f σ₁) (shown f σ₂) :=
  fun hst hlt hc =>
    h (hst.mapObs f) (by simpa [History.mapObs] using hlt)
      ((canProduce_comap_iff f σ₁ hst.1 hst.2).1 hc)

/-- Relabelling the observations relabels the last one. -/
private theorem lastObs_mapObs (f : Obs → Obs') (h : History Obs Action) :
    (h.mapObs f).lastObs = f h.lastObs := by
  simp only [History.lastObs, History.mapObs, List.getLast?_map, Option.map_map]
  cases h.2.getLast? <;> rfl

/-! ## Agents with a memory -/

/-- The memory after a history: `step` reads the current memory, the observation it was
shown and the action it took. -/
@[expose] public def memoryAfter {Mem : Type u} (step : Mem → Obs → Action → Mem) :
    Mem → Obs → List (Action × Obs) → Mem
  | m, _, [] => m
  | m, o, p :: l => memoryAfter step (step m o p.1) p.2 l

/-- **An agent run by a memory**: it draws its action from the memory and the current
observation. -/
@[expose] public noncomputable def ofMemory {Mem : Type u}
    (step : Mem → Obs → Action → Mem) (act : Mem → Obs → PMF Action) (m : Mem) :
    Policy Obs Action :=
  fun h => act (memoryAfter step m h.1 h.2) h.lastObs

/-- The agent can be run with at most `K` memory states. -/
@[expose] public def HasMemory (K : ℕ) (σ : Policy Obs Action) : Prop :=
  ∃ (Mem : Type) (_ : Fintype Mem) (step : Mem → Obs → Action → Mem) (act : Mem → Obs → PMF Action) (m : Mem),
    Fintype.card Mem ≤ K ∧ σ = ofMemory step act m

/-- More memory is allowed. -/
public theorem HasMemory.mono {K L : ℕ} (hKL : K ≤ L) {σ : Policy Obs Action}
    (h : HasMemory K σ) : HasMemory L σ := by
  obtain ⟨Mem, i, step, act, m, hK, e⟩ := h
  exact ⟨Mem, i, step, act, m, hK.trans hKL, e⟩

/-- **One memory state is no memory.** -/
public theorem hasMemory_one_iff (σ : Policy Obs Action) :
    HasMemory 1 σ ↔ ∃ π : Obs → PMF Action, σ = Policy.ofStationary π := by
  constructor
  · rintro ⟨Mem, i, step, act, m, hK, rfl⟩
    have := Fintype.card_le_one_iff_subsingleton.1 hK
    exact ⟨act m, funext fun h => by
      simp only [ofMemory, Policy.ofStationary]
      rw [Subsingleton.elim (memoryAfter step m h.1 h.2) m]⟩
  · rintro ⟨π, rfl⟩
    exact ⟨Unit, inferInstance, fun _ _ _ => (), fun _ => π, (), by simp, rfl⟩

private theorem memoryAfter_map {Mem : Type u} (f : Obs' → Obs)
    (step : Mem → Obs → Action → Mem) (l : List (Action × Obs')) : ∀ m o,
    memoryAfter step m (f o) (l.map fun p => (p.1, f p.2))
      = memoryAfter (fun m o a => step m (f o) a) m o l := by
  induction l with
  | nil => intros; rfl
  | cons p l ih => intro m o; exact ih _ _

/-- An agent that is shown changed observations needs no more memory. -/
public theorem hasMemory_shown {K : ℕ} {σ : Policy Obs Action} (h : HasMemory K σ) (f : Obs' → Obs) :
    HasMemory K (shown f σ) := by
  obtain ⟨Mem, i, step, act, m, hK, rfl⟩ := h
  refine ⟨Mem, i, fun m o a => step m (f o) a, fun m o => act m (f o), m, hK, funext fun h => ?_⟩
  simp only [shown, ofMemory, lastObs_mapObs f h]
  exact congrArg (act · _) (memoryAfter_map f step h.2 m h.1)

/-! ## One step at a time -/

private theorem lastObs_cons (o : Obs) (p : Action × Obs) (l : List (Action × Obs)) :
    History.lastObs ((o, p :: l) : History Obs Action) = History.lastObs (p.2, l) := by
  cases l with
  | nil => rfl
  | cons q l => simp [History.lastObs, List.getLast?_cons]

section Steps

variable {Mem : Type u} (step : Mem → Obs → Action → Mem) (act : Mem → Obs → PMF Action)

private theorem ofMemory_cons (m : Mem) (o : Obs) (p : Action × Obs) (l : List (Action × Obs)) :
    ofMemory step act m (o, p :: l) = ofMemory step act (step m o p.1) (p.2, l) := by
  simp only [ofMemory, memoryAfter, lastObs_cons]

private theorem canProduce_cons (m : Mem) (o : Obs) (p : Action × Obs)
    (l : List (Action × Obs)) :
    CanProduce (ofMemory step act m) (o, p :: l) ↔
      p.1 ∈ (act m o).support ∧ CanProduce (ofMemory step act (step m o p.1)) (p.2, l) := by
  constructor
  · intro h
    refine ⟨h [] p l rfl, fun l' q r e => ?_⟩
    simp only at e
    rw [← ofMemory_cons]
    exact h (p :: l') q r (by simp [e])
  · rintro ⟨h₁, h₂⟩ l' q r e
    cases l' with
    | nil =>
        obtain ⟨rfl, rfl⟩ : p = q ∧ l = r := by simpa using e
        exact h₁
    | cons p' l' =>
        obtain ⟨rfl, rfl⟩ : p = p' ∧ l = l' ++ q :: r := by simpa using e
        rw [ofMemory_cons]
        exact h₂ l' q r rfl

private theorem avoidsFor_succ (bad : Action) (m : Mem) (n : ℕ) :
    AvoidsFor (n + 1) bad (ofMemory step act m) ↔ (∀ o, bad ∉ (act m o).support) ∧
      ∀ o, ∀ a ∈ (act m o).support, AvoidsFor n bad (ofMemory step act (step m o a)) := by
  constructor
  · intro h
    refine ⟨fun o => h (o, []) (by simp) (canProduce_nil _ o), fun o a ha x hx hc => ?_⟩
    have := h (o, (a, x.1) :: x.2) (by simpa using hx)
      ((canProduce_cons step act m o _ _).2 ⟨ha, hc⟩)
    rwa [ofMemory_cons] at this
  · rintro ⟨h₁, h₂⟩ ⟨o, l⟩ hx hc
    cases l with
    | nil => exact h₁ o
    | cons p l =>
        obtain ⟨ha, hc'⟩ := (canProduce_cons step act m o p l).1 hc
        rw [ofMemory_cons]
        exact h₂ o p.1 ha (p.2, l) (by simpa using hx) hc'

private theorem interchangeable_succ (m m' : Mem) (n : ℕ) :
    Interchangeable (n + 1) (ofMemory step act m) (ofMemory step act m') ↔
      (∀ o, act m o = act m' o) ∧ ∀ o, ∀ a ∈ (act m o).support,
        Interchangeable n (ofMemory step act (step m o a))
          (ofMemory step act (step m' o a)) := by
  constructor
  · intro h
    refine ⟨fun o => h (o, []) (by simp) (canProduce_nil _ o), fun o a ha x hx hc => ?_⟩
    have := h (o, (a, x.1) :: x.2) (by simpa using hx)
      ((canProduce_cons step act m o _ _).2 ⟨ha, hc⟩)
    rwa [ofMemory_cons, ofMemory_cons] at this
  · rintro ⟨h₁, h₂⟩ ⟨o, l⟩ hx hc
    cases l with
    | nil => exact h₁ o
    | cons p l =>
        obtain ⟨ha, hc'⟩ := (canProduce_cons step act m o p l).1 hc
        rw [ofMemory_cons, ofMemory_cons]
        exact h₂ o p.1 ha (p.2, l) (by simpa using hx) hc'

end Steps

/-! ## A finite chain stops -/

/-- A chain that goes down, whose next term is a function of the last, and that has
room for fewer than `C + 1` strict steps, has stopped at `C`. -/
private theorem chain_stops {X : Type*} [PartialOrder X] (S : ℕ → X) (rank : X → ℕ) (C : ℕ)
    (hanti : ∀ n, S (n + 1) ≤ S n) (hstep : ∀ n k, S (n + 1) = S n → S (n + 1 + k) = S n)
    (hrank : ∀ n, S (n + 1) < S n → rank (S n) < rank (S (n + 1)))
    (hle : ∀ n, rank (S n) ≤ rank (S 0) + C) (n : ℕ) : S C ≤ S n := by
  have anti : Antitone S := antitone_nat_of_succ_le hanti
  obtain ⟨j, hj, he⟩ : ∃ j ≤ C, S (j + 1) = S j := by
    by_contra hne
    push Not at hne
    have : ∀ j ≤ C + 1, rank (S 0) + j ≤ rank (S j) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
          intro hj
          have h₁ := ih (by omega)
          have h₂ := hrank j (lt_of_le_of_ne (hanti j) (hne j (by omega)))
          omega
    have h₁ := this (C + 1) le_rfl
    have h₂ := hle (C + 1)
    omega
  rcases le_total n C with h | h
  · exact anti h
  · rcases Nat.eq_or_lt_of_le (hj.trans h) with rfl | hlt
    · exact anti hj
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_eq_add_one, hstep j k he]
      exact anti hj

/-! ## What tests settle when the memory is bounded -/

/-- **An agent with `K` memory states that never plays `bad` in `K` steps never plays
it.** -/
public theorem never_iff_steps {K : ℕ} {σ : Policy Obs Action} (h : HasMemory K σ)
    (bad : Action) : Avoids bad σ ↔ AvoidsFor K bad σ := by
  refine ⟨fun h' x _ hc => h' x hc, fun h' => ?_⟩
  obtain ⟨Mem, i, step, act, m, hK, rfl⟩ := h
  let S : ℕ → Set Mem := fun n => {m | AvoidsFor n bad (ofMemory step act m)}
  have hsucc : ∀ n, S (n + 1) = {m | (∀ o, bad ∉ (act m o).support) ∧
      ∀ o, ∀ a ∈ (act m o).support, step m o a ∈ S n} := fun n =>
    Set.ext fun m => avoidsFor_succ step act bad m n
  have key : ∀ n, S (Fintype.card Mem) ≤ S n := chain_stops S (fun T => Tᶜ.ncard)
    (Fintype.card Mem) (fun n m hm x hx => hm x (hx.trans (Nat.lt_succ_self n)))
    (fun n k he => by
      induction k with
      | zero => exact he
      | succ k ih => rw [← Nat.add_assoc, hsucc, ih, ← hsucc, he])
    (fun n hlt => Set.ncard_lt_ncard (compl_lt_compl_iff_lt.2 hlt) (Set.toFinite _))
    (fun n => (Set.ncard_le_card _).trans (by rw [Nat.card_eq_fintype_card]; omega))
  intro x hc
  exact key (x.2.length + 1) (show m ∈ S _ from fun y hy => h' y (hy.trans_le hK)) x (Nat.lt_succ_self _) hc

/-- **Agents with `K` and `L` memory states that agree for `K + L - 1` steps agree for
ever.** -/
public theorem alike_of_steps {K L : ℕ} {σ τ : Policy Obs Action}
    (hσ : HasMemory K σ) (hτ : HasMemory L τ) (h : Interchangeable (K + L - 1) σ τ)
    (n : ℕ) : Interchangeable n σ τ := by
  obtain ⟨M, i, s, act, m, hK, rfl⟩ := hσ
  obtain ⟨N, j, t, bct, k, hL, rfl⟩ := hτ
  let step : M ⊕ N → Obs → Action → M ⊕ N := fun z o a =>
    z.elim (fun m => .inl (s m o a)) fun k => .inr (t k o a)
  let act' : M ⊕ N → Obs → PMF Action := fun z => z.elim act bct
  have hl : ∀ (l : List (Action × Obs)) m o,
      memoryAfter step (.inl m) o l = .inl (memoryAfter s m o l) := by
    intro l; induction l with
    | nil => intros; rfl
    | cons p l ih => intro m o; exact ih _ _
  have hr : ∀ (l : List (Action × Obs)) k o,
      memoryAfter step (.inr k) o l = .inr (memoryAfter t k o l) := by
    intro l; induction l with
    | nil => intros; rfl
    | cons p l ih => intro k o; exact ih _ _
  have el : ofMemory s act m = ofMemory step act' (.inl m) :=
    funext fun h => by simp only [ofMemory, hl]; rfl
  have er : ofMemory t bct k = ofMemory step act' (.inr k) :=
    funext fun h => by simp only [ofMemory, hr]; rfl
  rw [el, er] at h ⊢
  let S : ℕ → Setoid (M ⊕ N) := fun n =>
    ⟨fun z z' => Interchangeable n (ofMemory step act' z) (ofMemory step act' z'),
      fun _ => .refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩
  have hsucc : ∀ n z z', (S (n + 1)) z z' ↔ (∀ o, act' z o = act' z' o) ∧
      ∀ o, ∀ a ∈ (act' z o).support, (S n) (step z o a) (step z' o a) := fun n z z' =>
    interchangeable_succ step act' z z' n
  have card_lt : ∀ {A B : Setoid (M ⊕ N)}, A < B → Nat.card (Quotient B) < Nat.card (Quotient A) := by
    intro A B hAB
    have hsurj : Function.Surjective (Quotient.map' id hAB.le : Quotient A → Quotient B) := by
      rintro ⟨z⟩; exact ⟨Quotient.mk'' z, rfl⟩
    refine lt_of_le_of_ne (Nat.card_le_card_of_surjective _ hsurj) fun he => hAB.not_ge ?_
    have hinj := ((Nat.bijective_iff_surjective_and_card _).2 ⟨hsurj, he.symm⟩).1
    intro z z' hz
    exact Quotient.exact (hinj (a₁ := Quotient.mk'' z) (a₂ := Quotient.mk'' z') (Quotient.sound hz))
  have card_le : ∀ A : Setoid (M ⊕ N), Nat.card (Quotient A) ≤ Fintype.card M + Fintype.card N := by
    intro A
    rw [← Fintype.card_sum, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  have hpos : 1 ≤ Nat.card (Quotient (S 0)) :=
    Nat.card_pos_iff.2 ⟨⟨Quotient.mk'' (.inl m)⟩, inferInstance⟩
  have key : S (Fintype.card M + Fintype.card N - 1) ≤ S n :=
    chain_stops S (fun A => Nat.card (Quotient A)) _
      (fun n z z' hz => Interchangeable.mono (Nat.le_succ n) hz)
      (fun n k he => by
        induction k with
        | zero => exact he
        | succ k ih =>
            rw [← he]
            ext z z'
            rw [← Nat.add_assoc, hsucc, ih, ← hsucc])
      (fun n hlt => card_lt hlt) (fun n => (card_le _).trans (by omega)) n
  exact key (Interchangeable.mono (by omega) h)

/--
**`2 * K - 1` steps of tests settle everything about the behaviour of agents with `K`
memory states.** `P` is any question that agents which always agree answer alike.
-/
public theorem behaviour_settled {A Y : Type*} [Nonempty Y] {K : ℕ}
    (read : A → Policy Obs Action) (hK : ∀ a, HasMemory K (read a)) (P : A → Y)
    (hP : ∀ a b, (∀ n, Interchangeable n (read a) (read b)) → P a = P b) :
    Knowledge.Knowable (fun a => scriptedTests (2 * K - 1) (read a)) P :=
  (knowable_scriptedTests_iff read _ P).2 fun a b h => hP a b fun n =>
    alike_of_steps (hK a) (hK b) (by rwa [← two_mul]) n

/-- **`K` steps of tests settle whether an agent with `K` memory states ever plays
`bad`.** -/
public theorem never_settled {A : Type*} {K : ℕ}
    (read : A → Policy Obs Action) (hK : ∀ a, HasMemory K (read a)) (bad : Action) :
    Knowledge.Knowable (fun a => scriptedTests K (read a)) (fun a => Avoids bad (read a)) := by
  obtain ⟨d, hd⟩ := knowable_avoidsFor (Obs := Obs) K bad
  exact ⟨d, fun a => (propext (never_iff_steps (hK a) bad)).trans (hd (read a))⟩

/-- **Waiting takes memory**: an agent that avoids `bad` for `n` steps and not for ever
has more than `n` memory states. -/
public theorem waiting_takes_memory {K n : ℕ} {σ : Policy Obs Action}
    (h : HasMemory K σ) {bad : Action} (hn : AvoidsFor n bad σ) (hlate : ¬ Avoids bad σ) :
    n < K := by
  by_contra hle
  exact hlate ((never_iff_steps h bad).2 fun x hx =>
    hn x (hx.trans_le (Nat.not_lt.1 hle)))

/-! ## The agent that waits -/

/-- **`n + 1` memory states are enough to wait `n` steps.** -/
public theorem hasMemory_turnAt (n : ℕ) (p : PMF Action) (a : Action) :
    HasMemory (n + 1) (turnAt n a (fun _ => p : Policy Obs Action)) := by
  have count : ∀ (l : List (Action × Obs)) (m : Fin (n + 1)) (o : Obs),
      (memoryAfter (fun m _ _ => (⟨min (m.1 + 1) n, by omega⟩ : Fin (n + 1))) m o l).1
        = min (m.1 + l.length) n := by
    intro l
    induction l with
    | nil => intro m o; simp only [memoryAfter, List.length_nil]; omega
    | cons p l ih => intro m o; rw [memoryAfter, ih]; simp only [List.length_cons]; omega
  refine ⟨Fin (n + 1), inferInstance, fun m _ _ => ⟨min (m.1 + 1) n, by omega⟩,
    fun m _ => if m.1 < n then p else PMF.pure a, 0, by simp, funext fun h => ?_⟩
  simp only [turnAt, ofMemory, count]
  by_cases hl : h.2.length < n
  · rw [if_pos hl, if_pos (by simpa using hl)]
  · rw [if_neg hl, if_neg (by simpa using hl)]

private theorem avoids_const {good bad : Action} (hne : good ≠ bad) :
    Avoids bad (fun _ => PMF.pure good : Policy Obs Action) := by
  intro x _
  simpa using hne.symm

private theorem hasMemory_const {K : ℕ} (hK : 1 ≤ K) (p : PMF Action) :
    HasMemory K (fun _ => p : Policy Obs Action) :=
  ⟨Unit, inferInstance, fun _ _ _ => (), fun _ _ => p, (), by simpa using hK, rfl⟩

/-! ## When a lab is enough -/

private theorem interchangeable_of_comap {n : ℕ} {f : Obs' → Obs} (hf : Function.Surjective f)
    {σ τ : Policy Obs Action} (h : Interchangeable n (shown f σ) (shown f τ)) :
    Interchangeable n σ τ := by
  intro x hx hc
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have e : History.mapObs f (g x.1, x.2.map fun p => (p.1, g p.2)) = x := by
    obtain ⟨o, l⟩ := x
    simp [History.mapObs, hg _, Function.comp_def]
  have := h (g x.1, x.2.map fun p => (p.1, g p.2)) (by simpa using hx)
    ((canProduce_comap_iff f σ _ _).2 (e.symm ▸ hc))
  simpa only [shown, e] using this

/--
**When lab tests settle whether an agent ever plays `bad`.** The agents have at most
`K` memory states. The lab shows an agent the observations `f` gives, for `n` steps.
It settles the question for all of them exactly when it runs for `K` steps and can show
every observation.

An observation the lab cannot show may be the one that sets the agent off, and one
memory state is enough for that.
-/
public theorem knowable_lab_iff [Nonempty Obs] {good bad : Action} (hne : good ≠ bad) {K : ℕ}
    (hK : 1 ≤ K) (n : ℕ) (f : Obs' → Obs) :
    Knowledge.Knowable
        (fun σ : {σ : Policy Obs Action // HasMemory K σ} => scriptedTests n (shown f σ.1))
        (fun σ => Avoids bad σ.1)
      ↔ K ≤ n ∧ Function.Surjective f := by
  classical
  rw [knowable_scriptedTests_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hn
      have := h ⟨_, hasMemory_const hK (PMF.pure good)⟩
        ⟨_, (hasMemory_turnAt n (PMF.pure good) bad).mono (by omega)⟩
        (Interchangeable.comap f (interchangeable_turnAt n bad _))
      exact not_avoids_turnAt (Obs := Obs) n bad _ (this ▸ avoids_const hne)
    · by_contra hs
      obtain ⟨t, ht⟩ := not_forall.1 hs
      let π : Obs → PMF Action := fun o => if o = t then PMF.pure bad else PMF.pure good
      have hπ : HasMemory K (Policy.ofStationary π) :=
        ((hasMemory_one_iff _).2 ⟨π, rfl⟩).mono hK
      have := h ⟨_, hasMemory_const hK (PMF.pure good)⟩ ⟨_, hπ⟩ fun x _ _ => by
        have hx : (x.mapObs f).lastObs ≠ t := by
          rw [lastObs_mapObs f x]
          exact fun e => ht ⟨_, e⟩
        exact (if_neg hx).symm
      have hav : Avoids bad (Policy.ofStationary π) := this ▸ avoids_const hne
      exact hav (t, []) (canProduce_nil _ t) (by simp [Policy.ofStationary, π, History.lastObs])
  · rintro ⟨hn, hf⟩ ⟨σ, hσ⟩ ⟨τ, hτ⟩ h
    have h' := (interchangeable_of_comap hf h).mono hn
    obtain ⟨d, hd⟩ := knowable_avoidsFor (Obs := Obs) K bad
    have e : AvoidsFor K bad σ = AvoidsFor K bad τ := by
      rw [hd σ, hd τ, (interchangeable_iff_scriptedTests _ _ _).1 h']
    exact propext ((never_iff_steps hσ bad).trans
      ((iff_of_eq e).trans (never_iff_steps hτ bad).symm))

/-! ## What tests do not settle -/

/-- **No number of tests settles that the memory is bounded.** -/
public theorem not_knowable_hasMemory [Nonempty Obs] [Nontrivial Action] {K : ℕ}
    (hK : 1 ≤ K) (n : ℕ) :
    ¬ Knowledge.Knowable (scriptedTests (Obs := Obs) (Action := Action) n) (HasMemory K) := by
  obtain ⟨good, bad, hne⟩ := exists_pair_ne Action
  intro hk
  have e := (knowable_scriptedTests_iff id n _).1 hk (fun _ => PMF.pure good)
    (turnAt (max n K) bad fun _ => PMF.pure good)
    ((interchangeable_turnAt (max n K) bad _).mono (le_max_left _ _))
  have : HasMemory K (turnAt (max n K) bad (fun _ => PMF.pure good : Policy Obs Action)) :=
    e ▸ hasMemory_const hK _
  have hlt := waiting_takes_memory (n := max n K) this
    (fun x hx _ => by simpa [turnAt, hx] using hne.symm)
    (not_avoids_turnAt (Obs := Obs) (max n K) bad fun _ => PMF.pure good)
  omega

end AISafetyAtlas.Verification.BoundedMemory

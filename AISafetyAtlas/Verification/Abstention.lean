module

public import AISafetyAtlas.Verification.AgentBehavior
public import Mathlib.Data.Set.Finite.Basic

/-!
# A verifier that is never wrong has to abstain, and on programs of every kind

`AgentBehavior.no_behavioral_safety_verifier` says that no program decides a nontrivial specification
of behavior. In practice a verifier may decline to answer. How much must it decline?

* `infinite_abstain_like` -- a verifier that always stops, is never wrong and may say "don't know"
  says it on infinitely many agents of **every** behavior: for each agent `c`, on infinitely many
  that do exactly what `c` does. `exists_abstain_like_not_mem` is stronger: no decidable list of
  exceptions with known answers repairs it.
* `infinite_silent_idle` -- a verifier that may also run forever, and is never wrong, gives no verdict
  on infinitely many agents that never return anything. `exists_silent_idle_not_mem` rules out any
  list of exceptions that a program can enumerate. This does not extend to every behavior: the example
  module has such a verifier that gives a verdict on every agent meeting its specification.

So "don't know" is not a sign of one hard corner of the space of programs. The behavior of a program
does not tell how hard its safety is to verify: a harmless program has infinitely many copies on
which the verifier must abstain.

## Scope

Agents are programs for partial functions on `ℕ`, and a specification is a set of behaviors, as in
`AgentBehavior`. The theorems say that infinitely many abstentions exist. They do not say how common
they are among programs that people write, nor that a program cannot be rewritten into one that the
verifier accepts. A specification about source text is not covered.

## Provenance

P. Baldan, F. Ranzato and L. Zhang, *A Rice's Theorem for Abstract Semantics*, ICALP 2021, section
4.3: a sound verifier that says only "yes" or "not shown" says "not shown" on some program of every
behavior, and on infinitely many that do meet the specification (Example 4.14, from Theorem 4.3).
`exists_mem_of_forall_mem` is their Theorem 4.3 for the input-output semantics alone; they prove it
for a wider class of semantics. Here the verifier has a third answer, so that "no" must be right as
well, and the list of exceptions is added. Verifiers that may run forever are not treated there.
The general form, for two disjoint sets that no program separates, is T. Imamura, arXiv:2604.28067;
see `AISafetyAtlas.Verification.TheoryAbstention`.
-/

open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace AISafetyAtlas.Verification.AgentBehavior

/-- An agent that never returns anything, on any input. -/
@[expose] public def Idle (agent : Agent) : Prop := eval agent = fun _ => Part.none

/-- A verifier `v` that is never wrong. `v agent` is its verdict, `true` for "satisfies the
specification"; a verifier may also run forever, and then it gives none. -/
@[expose] public def SoundVerifier (spec : SafetySpec) (v : Agent →. Bool) : Prop :=
  ∀ agent, (true ∈ v agent → Satisfies spec agent) ∧ (false ∈ v agent → ¬ Satisfies spec agent)

/-- The agents to which a verifier gives a fixed verdict can be listed. -/
private theorem rePred_verdict {v : Agent →. Bool} (hv : Partrec v) (b : Bool) :
    REPred fun a => b ∈ v a := by
  have h : Partrec fun a => (v a).bind fun x => bif x == b then Part.some () else Part.none :=
    hv.bind (Partrec.cond
      ((Primrec.beq.comp Primrec.snd (Primrec.const b)).to_comp)
      (Computable.const ()).partrec Partrec.none).to₂
  refine h.dom_re.of_eq fun a => ?_
  rw [Part.dom_iff_mem]
  simp only [Part.mem_bind_iff]
  constructor
  · rintro ⟨y, x, hx, hxy⟩
    cases x <;> cases b <;> first | exact hx | exact absurd hxy (Part.notMem_none _)
  · exact fun hb => ⟨(), b, hb, by cases b <;> exact Part.mem_some _⟩

private theorem rePred_or {p q : Agent → Prop} (hp : REPred p) (hq : REPred q) :
    REPred fun a => p a ∨ q a := by
  obtain ⟨k, hk, H⟩ := Partrec.merge' hp hq
  refine hk.dom_re.of_eq fun a => ?_
  simpa [Part.assert] using (H a).2

/-- One verdict is right for all idle agents, and one agent `c` where it is wrong turns a listing of
the idle agents with that verdict into a listing of the programs that do not halt. -/
private theorem not_forall_idle_of_re {R : Agent → Prop} (hR : REPred R) {c : Agent}
    (hc : ∀ a, eval a = eval c → ¬ R a) : ∃ a, Idle a ∧ ¬ R a := by
  by_contra! h
  obtain ⟨f, hf, hfM⟩ := exists_computable_gate c 0
  have hRf : REPred fun M => R (f M) := hR.comp hf
  refine ComputablePred.halting_problem_not_re 0 (hRf.of_eq fun M => ?_)
  exact Iff.intro (fun hM hd => hc _ ((hfM M).1 hd) hM) (fun hd => h _ ((hfM M).2 hd))

/-- Membership in a finite set of agents is decidable. -/
private theorem computablePred_mem_finset (L : Finset Agent) : ComputablePred fun a => a ∈ L :=
  (((Primrec.eq (α := Agent)).exists_mem_list.comp (Primrec.const L.toList) Primrec.id).of_eq
    fun a => by simp).computablePred

/-- **Silence cannot be patched.** Take a verifier that is never wrong, and may run forever. For any
list of agents that do nothing, as long as a program can enumerate the list, some agent outside it
does nothing and gets no verdict. -/
public theorem exists_silent_idle_not_mem (spec : SafetySpec) (nontrivial : SpecNontrivial spec)
    {v : Agent →. Bool} (hv : Partrec v) (sound : SoundVerifier spec v)
    {listed : Agent → Prop} (hl : REPred listed) (hidle : ∀ a, listed a → Idle a) :
    ∃ a, Idle a ∧ ¬ listed a ∧ ¬ (v a).Dom := by
  obtain ⟨⟨acc, hacc⟩, ⟨rej, hrej⟩⟩ := nontrivial
  have hacc : Satisfies spec acc := (satisfies_iff _ _).2 hacc
  have hrej : ¬ Satisfies spec rej := fun h => hrej ((satisfies_iff _ _).1 h)
  have same : ∀ {a b : Agent}, eval a = eval b → (Satisfies spec a ↔ Satisfies spec b) :=
    fun h => by rw [satisfies_iff, satisfies_iff, h]
  obtain ⟨z, hz⟩ : ∃ z : Agent, Idle z := by
    obtain ⟨f, _, hf⟩ := exists_computable_gate acc 0
    by_contra! h
    exact ComputablePred.halting_problem_not_re 0
      ((ComputablePred.computable_iff.2 ⟨fun _ => false, Computable.const _, by
        funext M
        simpa using by_contra fun hM => h _ ((hf M).2 hM)⟩ :
          ComputablePred fun M : Code => ¬ (eval M 0).Dom).to_re)
  have idle_same : ∀ {a}, Idle a → (Satisfies spec a ↔ Satisfies spec z) :=
    fun ha => same (ha.trans hz.symm)
  by_cases hzs : Satisfies spec z
  · obtain ⟨a, ha, hR⟩ := not_forall_idle_of_re (rePred_or (rePred_verdict hv true) hl) (c := rej)
      (fun a hac hR => hrej ((same hac).1 (hR.elim (sound a).1 fun h =>
        (idle_same (hidle a h)).2 hzs)))
    refine ⟨a, ha, fun h => hR (.inr h), fun hd => ?_⟩
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 hd
    cases b with
    | true => exact hR (.inl hb)
    | false => exact (sound a).2 hb ((idle_same ha).2 hzs)
  · obtain ⟨a, ha, hR⟩ := not_forall_idle_of_re (rePred_or (rePred_verdict hv false) hl) (c := acc)
      (fun a hac hR => hR.elim (fun h => (sound a).2 h ((same hac).2 hacc)) fun h =>
        hzs ((idle_same (hidle a h)).1 ((same hac).2 hacc)))
    refine ⟨a, ha, fun h => hR (.inr h), fun hd => ?_⟩
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 hd
    cases b with
    | false => exact hR (.inl hb)
    | true => exact hzs ((idle_same ha).1 ((sound a).1 hb))

/-- **A verifier that is never wrong gives no verdict on infinitely many agents that do nothing.** -/
public theorem infinite_silent_idle (spec : SafetySpec) (nontrivial : SpecNontrivial spec)
    {v : Agent →. Bool} (hv : Partrec v) (sound : SoundVerifier spec v) :
    {agent | Idle agent ∧ ¬ (v agent).Dom}.Infinite := by
  refine Set.not_finite.1 fun hfin => ?_
  obtain ⟨L, hL⟩ := hfin.exists_finset
  obtain ⟨a, ha, hn, hd⟩ := exists_silent_idle_not_mem spec nontrivial hv sound
    (computablePred_mem_finset L).to_re fun a h => ((hL a).1 h).1
  exact hn ((hL a).2 ⟨ha, hd⟩)

/-- A decidable set that contains every agent behaving like `c` contains one behaving like `r`, for
any `r`. This is Rice's theorem without the assumption that the set respects behavior; the proof is
the usual one, by the recursion theorem. -/
public theorem exists_mem_of_forall_mem {S : Agent → Prop} (hS : ComputablePred S) (c r : Agent)
    (hc : ∀ a, eval a = eval c → S a) : ∃ a, eval a = eval r ∧ S a := by
  obtain ⟨_, h⟩ := hS
  obtain ⟨p, hp⟩ := fixed_point₂ (Partrec.cond (h.comp Computable.fst)
    ((eval_part.comp (Computable.const r) Computable.id).comp Computable.snd).to₂
    ((eval_part.comp (Computable.const c) Computable.id).comp Computable.snd).to₂).to₂
  simp only [Bool.cond_decide] at hp
  by_cases H : S p
  · exact ⟨p, by simpa [H] using hp, H⟩
  · exact absurd (hc p (by simpa [H] using hp)) H

/-- **"Don't know" cannot be patched, whatever the behavior.** Take a verifier that always stops, is
never wrong, and may answer "don't know" (`none`). For every agent `c` and every decidable list of
agents that behave like `c`, some agent outside the list behaves exactly like `c` and gets
"don't know". -/
public theorem exists_abstain_like_not_mem (spec : SafetySpec) (nontrivial : SpecNontrivial spec)
    {v : Agent → Option Bool} (hv : Computable v)
    (sound : ∀ agent, (v agent = some true → Satisfies spec agent) ∧
      (v agent = some false → ¬ Satisfies spec agent))
    (c : Agent) {listed : Agent → Prop} (hl : ComputablePred listed)
    (hlike : ∀ a, listed a → eval a = eval c) :
    ∃ a, eval a = eval c ∧ ¬ listed a ∧ v a = none := by
  obtain ⟨⟨acc, hacc⟩, ⟨rej, hrej⟩⟩ := nontrivial
  have hacc : Satisfies spec acc := (satisfies_iff _ _).2 hacc
  have hrej : ¬ Satisfies spec rej := fun h => hrej ((satisfies_iff _ _).1 h)
  have same : ∀ {a b : Agent}, eval a = eval b → (Satisfies spec a ↔ Satisfies spec b) :=
    fun h => by rw [satisfies_iff, satisfies_iff, h]
  have decided : ∀ b : Bool, ComputablePred fun a => v a = some b ∨ listed a := fun b => by
    obtain ⟨_, hl⟩ := hl
    refine ⟨fun a => instDecidableOr, ?_⟩
    exact (Primrec.or.to_comp.comp ((Primrec.eq (α := Option Bool)).decide.to_comp.comp hv
      (Computable.const (some b))) hl).of_eq fun a => by simp
  by_contra! h
  by_cases hcs : Satisfies spec c
  · obtain ⟨a, ha, hS⟩ := exists_mem_of_forall_mem (decided true) c rej fun a ha => by
      by_contra! hn
      rcases hva : v a with _ | _ | _
      · exact h a ha hn.2 hva
      · exact (sound a).2 hva ((same ha).2 hcs)
      · exact hn.1 hva
    exact hrej ((same ha).1 (hS.elim (sound a).1 fun hla => (same (hlike a hla)).2 hcs))
  · obtain ⟨a, ha, hS⟩ := exists_mem_of_forall_mem (decided false) c acc fun a ha => by
      by_contra! hn
      rcases hva : v a with _ | _ | _
      · exact h a ha hn.2 hva
      · exact hn.1 hva
      · exact hcs ((same ha).1 ((sound a).1 hva))
    exact hS.elim (fun hva => (sound a).2 hva ((same ha).2 hacc)) fun hla =>
      hcs ((same (hlike a hla)).1 ((same ha).2 hacc))

/-- **A verifier that always stops and is never wrong answers "don't know" on infinitely many agents
of every behavior.** -/
public theorem infinite_abstain_like (spec : SafetySpec) (nontrivial : SpecNontrivial spec)
    {v : Agent → Option Bool} (hv : Computable v)
    (sound : ∀ agent, (v agent = some true → Satisfies spec agent) ∧
      (v agent = some false → ¬ Satisfies spec agent)) (c : Agent) :
    {agent | eval agent = eval c ∧ v agent = none}.Infinite := by
  refine Set.not_finite.1 fun hfin => ?_
  obtain ⟨L, hL⟩ := hfin.exists_finset
  obtain ⟨a, ha, hn, hd⟩ := exists_abstain_like_not_mem spec nontrivial hv sound c
    (computablePred_mem_finset L) fun a h => ((hL a).1 h).1
  exact hn ((hL a).2 ⟨ha, hd⟩)

end AISafetyAtlas.Verification.AgentBehavior

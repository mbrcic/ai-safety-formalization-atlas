module

public import AISafetyAtlas.Verification.TheoryAbstention

/-!
# Peano arithmetic has infinitely many theorems on which a careful system abstains

`never_abstains_is_wrong` is the consequence in plain form: a computable system that answers every
question gets some settled question of Peano arithmetic wrong. `always_abstains` shows that the
hypotheses of the main theorem can be met, and `twoAnswers_abstains` that they can be met by a system that
says yes to a theorem and no to a refutable sentence.
-/

namespace AISafetyAtlas.Examples.Verification.TheoryAbstention

open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open AISafetyAtlas.Verification.TheoryAbstention

/-- **A computable system that always answers is wrong on something Peano arithmetic settles.** It says
yes to a sentence that is refuted, or no to a theorem. -/
public theorem never_abstains_is_wrong {v : ArithmeticSentence → Option Bool} (hv : Computable v)
    (total : ∀ σ, v σ ≠ none) :
    (∃ σ, 𝗣𝗔 ⊢ ∼σ ∧ v σ = some true) ∨ ∃ σ, 𝗣𝗔 ⊢ σ ∧ v σ = some false := by
  by_contra! h
  obtain ⟨σ, -, hσ⟩ := (infinite_abstain_provable 𝗣𝗔 hv h.1 h.2).nonempty
  exact total σ hσ

/-- The system that always abstains meets the hypotheses, for the weak theory `𝗥₀` as well. -/
public theorem always_abstains :
    {σ : ArithmeticSentence | 𝗥₀ ⊢ σ ∧ (none : Option Bool) = none}.Infinite ∧
      {σ : ArithmeticSentence | 𝗥₀ ⊢ ∼σ ∧ (none : Option Bool) = none}.Infinite :=
  ⟨infinite_abstain_provable 𝗥₀ (v := fun _ => none) (Computable.const _) (by simp) (by simp),
    infinite_abstain_refutable 𝗥₀ (v := fun _ => none) (Computable.const _) (by simp) (by simp)⟩

/-- The system that knows one theorem `a` and one refutable sentence `b`. -/
@[expose] public noncomputable def twoAnswers (a b σ : ArithmeticSentence) : Option Bool :=
  if σ = a then some true else if σ = b then some false else none

theorem twoAnswers_computable (a b : ArithmeticSentence) : Computable (twoAnswers a b) := by
  classical
  unfold twoAnswers
  exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const a)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const b)) (Primrec.const _)
      (Primrec.const _))).to_comp

/-- **A system that does answer.** It is right about `a` and about `b`, and still abstains on infinitely many
theorems of Peano arithmetic. -/
public theorem twoAnswers_abstains {a b : ArithmeticSentence} (ha : 𝗣𝗔 ⊢ a) (hb : 𝗣𝗔 ⊢ ∼b) :
    twoAnswers a b a = some true ∧ twoAnswers a b b = some false ∧
      {σ | 𝗣𝗔 ⊢ σ ∧ twoAnswers a b σ = none}.Infinite := by
  have cons : ∀ σ : ArithmeticSentence, 𝗣𝗔 ⊢ σ → 𝗣𝗔 ⊢ ∼σ → False := fun σ h1 h2 =>
    Set.disjoint_left.1 (computablyInseparable_provable_refutable 𝗣𝗔).disjoint h1 h2
  refine ⟨by simp [twoAnswers], ?_, infinite_abstain_provable 𝗣𝗔 (twoAnswers_computable a b)
    (fun σ h => ?_) (fun σ h => ?_)⟩
  · have hne : b ≠ a := fun h => cons a ha (h ▸ hb)
    rw [twoAnswers, if_neg hne, if_pos rfl]
  · unfold twoAnswers
    split_ifs with h1 h2
    · subst h1; exact (cons _ ha h).elim
    · simp
    · simp
  · unfold twoAnswers
    split_ifs with h1 h2
    · simp
    · subst h2; exact (cons _ h hb).elim
    · simp

/-- A question that a program decides, evenness, is answered without abstaining. -/
example : ∃ v : ℕ → Option Bool, Computable v ∧
    ∀ n, (n ∈ {n | n % 2 = 0} → v n = some true) ∧ (n ∉ {n | n % 2 = 0} → v n = some false) :=
  exists_verdict_of_computablePred (A := {n | n % 2 = 0})
    ⟨inferInstance, (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).to_comp⟩

end AISafetyAtlas.Examples.Verification.TheoryAbstention

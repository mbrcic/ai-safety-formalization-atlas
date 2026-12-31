import AISafetyAtlas.Examples.Causal.ConstructiveMap

/-!
# Geiger et al., "when M is acyclic, there is a single solution", as printed is false

Atticus Geiger et al., *Causal abstraction: a theoretical foundation for mechanistic
interpretability*, JMLR 26 (2025), 23-0058, pp. 7 and 8:

    Remark 6. [...] such that Y ≺ X — or Y is a parent of X — just in case there is a
    setting z of the variables Z = V \ {Y}, and two settings y, y′ of Y such that
    F_X(z, y) ≠ F_X(z, y′) [...] extended to indirect causation by taking its transitive
    closure ≺*. Throughout the paper, we will define mechanisms to take in partial settings
    of parent variables, though technically they take in total settings and depend only on
    the parent variables. When ≺* is irreflexive, we say the causal model is acyclic.

    Definition 8. [...] When M is acyclic, there is a single solution [...].

**The slip.** The set of variables may be infinite: Definitions 9 to 11 ask for finite sets
of variables where they need them. With infinitely many variables, a chain of causes can go
back without end. Then nothing says with which value it starts.

**The instance.** The variables are the integers, their values are bits, and each variable
copies the one before it. Its only parent is the one before it, and it depends only on this
parent, as Remark 6 asks. There is no loop. But "all false" and "all true" are both
solutions (`not_literal`).

Without the clause that a mechanism depends only on the parents, there can also be no
solution at all, and no parents either (`no_parents_no_solution`): the variables are the
natural numbers, and each one is true if only finitely many are true.

**The repair** adds that there are finitely many variables, as in all examples of the paper.
`existsUnique_solution_of_acyclic` proves it. For infinitely many variables,
`existsUnique_solution` has a condition on the mechanisms: each variable depends only on
earlier ones, in an order without endless descent. The chain on the integers has no such order.

Supplementary, not library: nothing imports this file. CI checks it with
`lake env lean docs/provenance/refutations/geiger-2025-acyclic-literal.lean`.
-/

open AISafetyAtlas.Causal.Interventions AISafetyAtlas.Examples.Causal.ConstructiveMap

namespace GeigerAcyclicLiteral

/-- Print's parents (Remark 6). -/
def Parent {V : Type} {Val : V → Type} (F : Mechanisms Val) (Y X : V) : Prop :=
  ∃ v w : Setting Val, (∀ Z, Z ≠ Y → v Z = w Z) ∧ F X v ≠ F X w

/-- The sentence as printed, for models whose mechanisms depend only on the parents. -/
def Literal : Prop :=
  ∀ (V : Type) (Val : V → Type) (_ : ∀ X, Nonempty (Val X)) (F : Mechanisms Val),
    (∀ X v w, (∀ Y, Parent F Y X → v Y = w Y) → F X v = F X w) →
    (∀ X, ¬ Relation.TransGen (Parent F) X X) → ∃! v, v ∈ solutions F

/-- Each integer copies the one before it. -/
def chain : Mechanisms (fun _ : ℤ => Bool) := fun X v => v (X - 1)

theorem parent_chain {Y X : ℤ} : Parent chain Y X ↔ Y = X - 1 := by
  constructor
  · rintro ⟨v, w, h, hne⟩
    by_contra hY
    exact hne (h (X - 1) (Ne.symm hY))
  · rintro rfl
    exact ⟨fun _ => false, fun Z => decide (Z = X - 1), fun Z hZ => by simp [hZ], by simp [chain]⟩

theorem not_literal : ¬ Literal := by
  intro h
  have up {a b : ℤ} (hab : Relation.TransGen (Parent chain) a b) : a < b := by
    induction hab with
    | single h => have := parent_chain.1 h; omega
    | tail _ h ih => have := parent_chain.1 h; omega
  obtain ⟨v, -, hv⟩ := h ℤ (fun _ => Bool) (fun _ => inferInstance) chain
    (fun X v w hvw => hvw _ (parent_chain.2 rfl)) fun X hX => lt_irrefl X (up hX)
  have e := congrFun ((hv (fun _ => false) fun _ => rfl).trans (hv (fun _ => true) fun _ => rfl).symm) (0 : ℤ)
  exact Bool.noConfusion e

/-- Without the clause about parents: a model in which no variable has a parent, and which has no solution. -/
theorem no_parents_no_solution : (∀ Y X, ¬ Parent finitelyMany Y X) ∧ solutions finitelyMany = ∅ := by
  refine ⟨fun Y X hYX => ?_, finitelyMany_no_solution⟩
  have : Y ∈ relevant (finitelyMany X) := hYX
  rw [finitelyMany_no_cause] at this
  exact this

/-- The repaired sentence, for finitely many variables. -/
theorem repaired (V : Type) [Finite V] (Val : V → Type) [∀ X, Nonempty (Val X)] (F : Mechanisms Val)
    (h : ∀ X, ¬ Relation.TransGen (Parent F) X X) : ∃! v, v ∈ solutions F :=
  existsUnique_solution_of_acyclic h

end GeigerAcyclicLiteral

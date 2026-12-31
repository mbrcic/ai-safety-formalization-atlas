import AISafetyAtlas.Examples.Learning.HeuristicArguments

/-!
# Christiano, Neyman and Xu, Appendix C.5: the claim for `inf sup` is false

Paul Christiano, Eric Neyman and Mark Xu, *Formalizing the presumption of independence*,
arXiv 2211.06738, version 1 (2022), Appendix C.5, p. 38.

    We could also consider completeness, the property that inf sup Ẽ(φ) = 1 whenever φ is
    true (or the even stronger property sup inf Ẽ(φ, π) = 1). [...] Unsurprisingly, we can
    also show that this property is impossible via a diagonalization argument. Define G by
    quining such that: G ⇔ inf sup Ẽ(G) < 1. If inf sup Ẽ(G) = 1, then G is false and hence
    ¬G is a true statement with inf sup Ẽ(¬G) = 0. Thus it can't possibly be the case that
    inf sup Ẽ(φ) = 1 for every true sentence φ.

**The slip.** From `Ẽ(¬φ) = 1 − Ẽ(φ)` one gets `inf sup Ẽ(¬G) = 1 − sup inf Ẽ(G)`, not
`1 − inf sup Ẽ(G)`. An estimate that goes up and down forever has `inf sup = 1` and
`sup inf = 0` for `G` and for `¬G`.

**The instance.** Two sentences, one true and one false, each the negation of the other. The
estimate is `1` for one of them while the number of arguments is even and for the other while
it is odd. `sure_of_every_truth` gives the same estimate for any language in which a sentence
and its negation are on two sides.

**The repair.** `inf sup Ẽ(φ) = 1` for every true `φ` is impossible if the estimate of `G` does
not swing over the whole range, that is, if `inf sup Ẽ(G) < sup inf Ẽ(G) + 1`
(`not_all_infSup_eq_one`). An estimate that settles on `G` satisfies this, because then the two
are equal. The bound is sharp: every estimator with `inf sup Ẽ(φ) = 1` for every true `φ` has
`inf sup Ẽ(G) = 1` and `sup inf Ẽ(G) = 0` (`swings_of_all_infSup_eq_one`), and the instance above
is one.

**What needs no condition.** `not_all_supInf_eq_one`: with print's own `G`, the stronger property
`sup inf Ẽ(φ) = 1` for every true `φ` is impossible.
-/

open AISafetyAtlas.Learning.HeuristicArguments AISafetyAtlas.Examples.Learning.HeuristicArguments

/-- C.5 as printed: for sentences with a negation, an estimate with values in `[0, 1]` and
`Ẽ(¬φ) = 1 − Ẽ(φ)`, and a sentence that says that its `inf sup` is less than `1`. -/
def LiteralC5 : Prop :=
  ∀ (Φ : Type) (truth : Φ → Prop) (neg : Φ → Φ) (E : Φ → Finset ℕ → ℝ) (G : Φ),
    (∀ φ, truth (neg φ) ↔ ¬ truth φ) → (∀ φ S, 0 ≤ E φ S ∧ E φ S ≤ 1) →
      (∀ φ S, E (neg φ) S = 1 - E φ S) → (truth G ↔ infSup E G < 1) →
        ¬ ∀ φ, truth φ → infSup E φ = 1

theorem not_literalC5 : ¬ LiteralC5 := by
  intro h
  obtain ⟨h1, h2⟩ := sure_of_every_truth (neg := not) (side := id) fun _ => rfl
  exact h Bool (· = true) not (swing id) false (by simp)
    (fun φ S => by unfold swing; split_ifs <;> norm_num) h1 (by simp [h2]) fun φ _ => h2 φ

/-- The repaired claim, with the same assumptions and the condition on `G`. -/
theorem repairedC5 (Φ : Type) (truth : Φ → Prop) (neg : Φ → Φ) (E : Φ → Finset ℕ → ℝ) (G : Φ)
    (hneg : ∀ φ, truth (neg φ) ↔ ¬ truth φ) (h01 : ∀ φ S, 0 ≤ E φ S ∧ E φ S ≤ 1)
    (hE : ∀ φ S, E (neg φ) S = 1 - E φ S) (hG : truth G ↔ infSup E G < 1)
    (hs : infSup E G < supInf E G + 1) : ¬ ∀ φ, truth φ → infSup E φ = 1 :=
  not_all_infSup_eq_one (fun φ S => (h01 φ S).1) (fun φ S => (h01 φ S).2) hE hneg hG hs

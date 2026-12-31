module

public import AISafetyAtlas.Goodhart.PairChoice

import Mathlib.Tactic

/-!
# Five voters, three answers, and somebody who chooses the pairs

* `two_winners` -- answer 0 beats both others by 3 to 2. With one choice of pairs it comes first, with another one answer 1 does.
* `never_third` -- answer 2 loses both comparisons and cannot be made first.
* `honest_scores` -- if scores explain all shares, only the true best can be first, and it can.
-/

namespace AISafetyAtlas.Examples.Goodhart.PairChoice

open AISafetyAtlas.Goodhart.PairChoice Finset

/-- The logistic function is a link. -/
public theorem link_logistic : Link logistic where
  mono x y h := by
    have := Real.exp_lt_exp.2 (neg_lt_neg h)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  symm x := by
    have := Real.exp_pos x
    rw [logistic, logistic, neg_neg, Real.exp_neg]; field_simp; ring

/-- **The same votes, two different winners.** -/
public theorem two_winners : ∃ w w' r r', Design w ∧ Design w' ∧ Fit logistic votes w r ∧ Fit logistic votes w' r' ∧ (∀ j, j ≠ 0 → r j < r 0) ∧ ∀ j, j ≠ 1 → r' j < r' 1 := by
  obtain ⟨-, ⟨w, r, h1, h2, h3⟩, w', r', k1, k2, k3⟩ := winner_displaced
  exact ⟨w, w', r, r', h1, k1, h2, k2, h3, k3⟩

/-- **Answer 2 can never be first:** it wins no comparison. -/
public theorem never_third : ¬ CanTop logistic votes 2 := by
  refine loser_never_top link_logistic (b := 0) (by decide) fun j hj => ?_
  have : #{v : Fin 5 | place v 2 < place v j} ≤ 2 := by revert j; decide
  have : (#{v : Fin 5 | place v 2 < place v j} : ℝ) ≤ 2 := by exact_mod_cast this
  rw [votes]; linarith

/-- True scores for three answers. -/
@[expose] public def truth : Fin 3 → ℝ := ![2, 1, 0]

private theorem margins : Margins logistic (fun i j => logistic (truth i - truth j)) fun i j => truth i - truth j where
  share _ _ _ := rfl
  both i j _ := by
    have := link_logistic.symm (truth i - truth j)
    rw [neg_sub] at this; linarith

/-- The true scores come out of some design. -/
public theorem truth_fits : ∃ w, Design w ∧ Fit logistic (fun i j => logistic (truth i - truth j)) w truth :=
  (fit_iff link_logistic margins truth).2 fun _ ⟨_, _, _, _, _, h⟩ => lt_irrefl _ h

/-- **If scores explain all shares, only the best answer can be first.** -/
public theorem honest_scores (a : Fin 3) : CanTop logistic (fun i j => logistic (truth i - truth j)) a ↔ a = 0 := by
  constructor
  · intro h
    by_contra ne
    have := exact_shares link_logistic (fun _ _ _ => rfl) h 0 (Ne.symm ne)
    revert this; fin_cases a
    · exact absurd rfl ne
    · norm_num [truth]
    · simp [truth]
  · rintro rfl
    obtain ⟨w, hw, h⟩ := truth_fits
    exact ⟨w, truth, hw, h, fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · norm_num [truth]
      · simp [truth]⟩

/-- All designs give the same scores then, up to a shift. -/
public theorem one_result {w : Fin 3 → Fin 3 → ℝ} (hw : Design w) {r : Fin 3 → ℝ} (h : Fit logistic (fun i j => logistic (truth i - truth j)) w r) : r 0 - r 2 = 2 := by
  have t : Fit logistic (fun i j => logistic (truth i - truth j)) w truth := fun i => sum_eq_zero fun _ _ => by rw [sub_self, mul_zero]
  rw [fit_unique link_logistic hw h t 0 2]; simp [truth]

/-- The tree behind the best answer, and a walk from it to the last one. -/
public theorem tree_and_walk : Nonempty (Tree (fun i j => truth i - truth j) 0) ∧ ∃ x, Walk (fun i j => truth i - truth j) 0 2 x :=
  ⟨(canTop_iff link_logistic margins 0).1 ((honest_scores 0).2 rfl), canTop_walk link_logistic margins ((honest_scores 0).2 rfl) 2⟩

end AISafetyAtlas.Examples.Goodhart.PairChoice

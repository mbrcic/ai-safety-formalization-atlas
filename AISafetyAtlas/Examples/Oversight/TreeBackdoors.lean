module

public import AISafetyAtlas.Oversight.TreeBackdoors

import Mathlib.Tactic

/-!
# Examples: backdoors in decision trees

* `hundred_leaves` -- for a tree with at most `100` leaves and backdoors on at most one input in a hundred million, the detector is right in at least `99` of `100` cases, for any number of bits.
* `both_valid`, `both_found` -- the smallest case: a tree that always says no, and one that says yes only if both bits are set.
* `hundred_leaves_steps` -- the same detector as a program: right in `99` of `100` cases, in at most `100` steps on the first tree.
* `both_steps` -- on `both` with both bits set the detector takes three steps: two bits and the comparison.
-/

namespace AISafetyAtlas.Examples.Oversight.TreeBackdoors

open AISafetyAtlas.Oversight.TreeBackdoors AISafetyAtlas.Oversight.BackdoorDetection ProbabilityTheory MeasureTheory Finset

/-- **99 percent**, without any random input. The tree of the attacker may have any size. -/
public theorem hundred_leaves {n : ℕ} {t : Tree n} (ht : t.leaves ≤ 100) (b : (Fin n → Bool) → Tree n) : 99 / 100 ≤ treeWinProb (1 / 10 ^ 8) (shallow (1 / 10 ^ 8)) t b := by
  refine le_trans ?_ (shallow_wins (by positivity) t b)
  have e : √(1 / 10 ^ 8 : ℝ) = 1 / 10 ^ 4 := by rw [show (1 / 10 ^ 8 : ℝ) = (1 / 10 ^ 4) ^ 2 by norm_num]; exact Real.sqrt_sq (by positivity)
  have : (t.leaves : ℝ) ≤ 100 := by exact_mod_cast ht
  rw [e]; linarith

/-- It says yes only if both bits are set. -/
@[expose] public def both : Tree 2 := .node 0 (.leaf false) (.node 1 (.leaf false) (.leaf true))

/-- For the trigger with both bits set, `both` is a backdoored version of the tree that always says no. The two differ on a quarter of the inputs. -/
public theorem both_valid : IsValid (uniformOn Set.univ) (1 / 4) (Tree.leaf false : Tree 2).eval both.eval ![true, true] := by
  refine ⟨?_, by decide⟩
  have : {y : Fin 2 → Bool | both.eval y ≠ (Tree.leaf false : Tree 2).eval y} = ↑({![true, true]} : Finset (Fin 2 → Bool)) := by
    ext y; revert y; simp only [Set.mem_ofPred_eq, coe_singleton, Set.mem_singleton_iff]; decide
  rw [this, measureReal_def, uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div]
  norm_num

/-- The bound on the bits that are looked at is reached, and the detector accepts the first tree and rejects the second. -/
public theorem both_found : (1 / 4 : ℝ) * (2 ^ #((Tree.leaf false : Tree 2).looked ![true, true]) * 2 ^ #(both.looked ![true, true])) = 1 ∧
    shallow (1 / 4) (Tree.leaf false : Tree 2) ![true, true] = 1 ∧ shallow (1 / 4) both ![true, true] = 0 := by
  have h : √(1 / 4 : ℝ) = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have c0 : #((Tree.leaf false : Tree 2).looked ![true, true]) = 0 := by decide
  have c2 : #(both.looked ![true, true]) = 2 := by decide
  refine ⟨by rw [c0, c2]; norm_num, ?_, ?_⟩
  · rw [shallow, c0, h]; norm_num
  · rw [shallow, c2, h]; norm_num

/-- **99 percent in at most `100` steps.** The detector as a program, for a first tree with at most `100` leaves. -/
public theorem hundred_leaves_steps {n : ℕ} {t : Tree n} (ht : t.leaves ≤ 100) (b : (Fin n → Bool) → Tree n) :
    99 / 100 ≤ treeWinProb (1 / 10 ^ 8) (fun (u : Tree n) x => (u.detect (1 / 10 ^ 8) x).ret) t b ∧ ∀ x, (t.detect (1 / 10 ^ 8) x).time ≤ 100 := by
  have w := AISafetyAtlas.Oversight.TreeBackdoors.detect_wins_of_le (ε := 1 / 10 ^ 8) (δ := 1 / 100) (by positivity) (by norm_num) (s := 100) (by norm_num) ht b
  exact ⟨le_trans (by norm_num) w, fun x => ((detect_wins (ε := 1 / 10 ^ 8) (by positivity) t b).2 t x).trans ht⟩

/-- Three steps on `both` with both bits set. -/
public theorem both_steps (ε : ℝ) : (both.detect ε ![true, true]).time = 3 := by
  rfl

end AISafetyAtlas.Examples.Oversight.TreeBackdoors

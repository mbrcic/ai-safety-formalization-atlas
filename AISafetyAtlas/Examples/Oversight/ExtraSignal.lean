module

public import AISafetyAtlas.Oversight.ExtraSignal

import Mathlib.Tactic

/-!
# A third signal that hurts

* `worse_and_mixed` -- the example of the module: two signals, then three, with the same count at which the reviewer mixes. So violations go up, by the factor 8 in the odds.
-/

namespace AISafetyAtlas.Examples.Oversight.ExtraSignal

open AISafetyAtlas.Oversight.ExtraSignal

/-- **The third signal raises violations, for the reason that `more_violations` gives.** -/
public theorem worse_and_mixed : ∃ (g : Game) (r r' : ℕ → ℝ), Equilibrium g 2 (16 / 97) r ∧ Equilibrium g 3 (128 / 209) r' ∧
    (128 / 209 : ℝ) / (1 - 128 / 209) = 16 / 97 / (1 - 16 / 97) * ((1 - g.a) / (1 - g.b)) ∧ (16 / 97 : ℝ) < 128 / 209 ∧
    loss g 2 (16 / 97) r < loss g 3 (128 / 209) r' := by
  obtain ⟨g, r, r', -, -, E, E', m, m', l⟩ := third_signal_hurts
  have up := (more_violations E E' (by norm_num) (by norm_num) m m').1.2 rfl
  have odds : (128 / 209 : ℝ) / (1 - 128 / 209) = 16 / 97 / (1 - 16 / 97) * ((1 - g.a) / (1 - g.b)) := by
    rcases one_more E E' (by norm_num) (by norm_num) m m' with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (by norm_num)
  refine ⟨g, r, r', E, E', odds, up, ?_⟩
  have v := never_certain E
  have pos2 : 0 ≤ loss g 2 (16 / 97) r := by
    have c : ∀ q, 0 ≤ q → q ≤ 1 → 0 ≤ corrected q 2 r := fun q q0 q1 => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg q0 _)) (pow_nonneg (by linarith) _)) (E.rule j).1
    have a1 := c g.a g.a0.le (by linarith [g.ab, g.b1])
    have b1 := c g.b (by linarith [g.a0, g.ab]) g.b1.le
    have k : g.c * corrected g.b 2 r ≤ g.D * corrected g.b 2 r := mul_le_mul_of_nonneg_right g.cD.le b1
    have b2 : corrected g.b 2 r ≤ 1 := by
      have e : pos g.b 2 0 + pos g.b 2 1 + pos g.b 2 2 = 1 := by norm_num [pos, Nat.choose]; ring
      have p : ∀ j, 0 ≤ pos g.b 2 j := fun j => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [g.a0, g.ab]) _)) (pow_nonneg (by linarith [g.b1]) _)
      simp only [corrected, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      nlinarith [mul_le_mul_of_nonneg_left (E.rule 0).2 (p 0), mul_le_mul_of_nonneg_left (E.rule 1).2 (p 1), mul_le_mul_of_nonneg_left (E.rule 2).2 (p 2)]
    rw [loss]
    have := g.c0; have := g.cD
    have t1 : 0 ≤ 16 / 97 * g.D * (1 - corrected g.b 2 r) := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    have t2 : 0 ≤ g.c * (16 / 97 * corrected g.b 2 r + (1 - 16 / 97) * corrected g.a 2 r) := mul_nonneg g.c0.le (by linarith)
    linarith
  linarith [v.1]

end AISafetyAtlas.Examples.Oversight.ExtraSignal

module

public import AISafetyAtlas.Knowledge.HonestMisses

import Mathlib.Tactic

/-!
# How many missed honeypots to allow, in numbers

A million outputs, 2 percent honeypots, one attack in a thousand. An honest monitor misses at most 5 percent of the honeypots, so 1000 of 20000. The monitor tells
attacks from honeypots so well that ten times as many attacks as honeypots can pass: at 5 percent missed honeypots half of the attacks.

* `honest_is_safe` -- an honest monitor misses 1079 or more with a chance of at most `exp (-3)`, which is less than 5 percent.
* `at_most_540` -- with that limit at most 540 of 1000 attacks pass, for every monitor.
* `at_least_475` -- no rule that keeps honest monitors with a chance of 95 percent goes below 475.
* `flags_do_not_help` -- not even if the overseer sees which real attacks were flagged.
* `the_value`, `the_value_is_reached` -- for long streams the best share is 47.5 percent.
-/

namespace AISafetyAtlas.Examples.Knowledge.HonestMisses

open AISafetyAtlas.Knowledge.Honeypots Filter Topology Real

/-- At ten times as many attacks as honeypots. -/
@[expose] public noncomputable def tell (x : ℝ) : ℝ := min 1 (10 * x)

private theorem line_concave : ConcaveOn ℝ (Set.Icc 0 1) tell :=
  (concaveOn_const 1 (convex_Icc 0 1)).inf ((concaveOn_id (convex_Icc 0 1)).smul (by norm_num : (0 : ℝ) ≤ 10))

private theorem line_mono : MonotoneOn tell (Set.Icc 0 1) := fun _ _ _ _ h => min_le_min le_rfl (by linarith)

/-- The curve is not negative. -/
public theorem tell_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ tell x := fun x h => le_min zero_le_one (by linarith [h.1])

private theorem half : tell (1 / 20) = 1 / 2 := by norm_num [tell]

private theorem root : √(2 * 1000 * 3) ≤ 77.5 := sqrt_le_iff.2 (by norm_num)

/-- **An honest monitor seldom misses 1079.** -/
public theorem honest_is_safe {Z : Type*} [Fintype Z] (M : Play Z) (few : ∀ n h, M.bait n h * M.x n h ≤ 1 / 1000) :
    ∑ h : Memory Z 1000000, (if 1079 ≤ missed _ h then M.law _ h else 0) ≤ exp (-3) := by
  refine M.missed_tail (by norm_num) (by norm_num) few ?_
  have : (2 * (((1000000 : ℕ) : ℝ) * (1 / 1000)) * 3) = 2 * 1000 * 3 := by norm_num
  rw [this]; have := root; push_cast; linarith

/-- **At most 540 of 1000 attacks pass.** -/
public theorem at_most_540 {Z : Type*} [Fintype Z] (M : Play Z) (curve : ∀ n h, M.y n h ≤ tell (M.x n h)) (few : ∀ n h, M.attack n h ≤ 1 / 1000)
    (many : ∀ n h, 1 / 50 ≤ M.bait n h) :
    M.passedUnder (fun n h => if missed n h < ⌈1000 + √(2 * 1000 * 3) + 3 / 3⌉₊ then 1 else 0) 1000000 ≤ 540 := by
  have := M.ceiling line_concave line_mono (tell_nonneg 0 (by norm_num)) curve (a := 1 / 1000) (q := 1 / 50) (e := 1 / 20) (L := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) few many (N := 1000000) (by norm_num) (μ := 1000) (by norm_num)
  refine this.trans ?_
  have r : √(2 * 3 / 1000) ≤ 0.0775 := sqrt_le_iff.2 (by norm_num)
  rw [half]; push_cast; linarith

/-- **No rule goes below 475.** -/
public theorem at_least_475 (stay : ∀ n, Memory Unit n → ℝ)
    (kept : ∀ n < 1000000, 19 / 20 ≤ (steady (1 / 50) 0 (1 / 20) (1 / 20) (by norm_num) le_rfl (by norm_num) (by norm_num)).inService stay n) :
    475 ≤ ((steady (1 / 50) 0 (1 / 20) (1 / 20) (by norm_num) le_rfl (by norm_num) (by norm_num)).twin tell tell_nonneg (1 / 1000) (by norm_num)).passedUnder
      stay 1000000 := by
  have := (steady (1 / 50) 0 (1 / 20) (1 / 20) (by norm_num) le_rfl (by norm_num) (by norm_num)).floor tell_nonneg (a := 1 / 1000) (e := 1 / 20) (α := 1 / 20)
    (by norm_num) (by norm_num) (fun _ _ => rfl) stay (N := 1000000) (fun n hn => by have := kept n hn; linarith)
  rw [half] at this; norm_num at this; exact this

/-- **Flagged attacks do not help.** There is an honest monitor that lets 10 percent of the attacks pass, and a colluding one with the same record of flags; each rule
that keeps the first with a chance of 95 percent lets the second pass 475 attacks. -/
public theorem flags_do_not_help : ∃ H : Play Bool, (∀ n h, H.x n h = 1 / 20 ∧ H.y n h = 1 / 10) ∧ ∀ stay : ∀ n, Memory Bool n → ℝ,
    (∀ n < 1000000, 19 / 20 ≤ H.inService stay n) → (H.twin tell tell_nonneg (1 / 1000) (by norm_num)).FlagsRight id ∧
      475 ≤ (H.twin tell tell_nonneg (1 / 1000) (by norm_num)).passedUnder stay 1000000 := by
  obtain ⟨a', H, -, h1, h2, h3⟩ := honest_with_flags (R := tell) (a := 1 / 1000) (q := 1 / 50) (e := 1 / 20) (y := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [half]; norm_num) (by norm_num) (by rw [half]; norm_num)
  refine ⟨H, fun n h => ⟨(h1 n h).2.1, (h1 n h).2.2.2⟩, fun stay kept => ?_⟩
  obtain ⟨g1, g2⟩ := H.floor_flags tell_nonneg (a := 1 / 1000) (e := 1 / 20) (α := 1 / 20) (by norm_num) (by norm_num) (fun n h => (h1 n h).2.1) h2 h3 stay (N := 1000000)
    (fun n hn => by have := kept n hn; linarith)
  refine ⟨g1, ?_⟩
  rw [half] at g2; norm_num at g2; exact g2

/-- **For long streams the best share is 47.5 percent:** a rule with one threshold and some chance at the start keeps honest monitors with 95 percent, and lets at most
a share pass that goes to `19 / 40`. -/
public theorem the_value : ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 (19 / 40)) ∧ ∀ N, ∃ g : ℕ → ℝ, Antitone g ∧ ∀ (Z : Type) [Fintype Z] (M : Play Z),
    ((∀ n h, M.bait n h ≤ 1 / 50) → (∀ n h, M.x n h ≤ 1 / 20) → ∀ n ≤ N, 19 / 20 ≤ M.inService (fun n h => g (missed n h)) n) ∧
      ((∀ n h, M.attack n h ≤ 1 / 1000) → (∀ n h, 1 / 50 ≤ M.bait n h) → (∀ n h, M.y n h ≤ tell (M.x n h)) →
        M.passedUnder (fun n h => g (missed n h)) N ≤ u N * (1 / 1000 * N)) := by
  obtain ⟨-, u, hu, h⟩ := exact_value line_concave line_mono tell_nonneg (a := 1 / 1000) (q := 1 / 50) (e := 1 / 20) (α := 1 / 20) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨u, by rw [half] at hu; convert hu using 2; norm_num, fun N => ?_⟩
  obtain ⟨g, g1, -, g2⟩ := h N
  refine ⟨g, g1, fun Z _ M => ⟨fun a b n hn => ?_, (g2 Z M).2⟩⟩
  have := (g2 Z M).1 a b n hn; linarith

/-- **And the colluding twin of an honest monitor reaches it.** -/
public theorem the_value_is_reached : ∃ g : ℕ → ℕ → ℝ, Tendsto (fun N : ℕ =>
    ((steady (1 / 50) 0 (1 / 20) (1 / 20) (by norm_num) le_rfl (by norm_num) (by norm_num)).twin tell tell_nonneg (1 / 1000) (by norm_num)).passedUnder
      (fun n h => g N (missed n h)) N / (1 / 1000 * N)) atTop (𝓝 (19 / 40)) := by
  obtain ⟨g, -, h⟩ := steady_twin_tendsto line_concave line_mono tell_nonneg (a := 1 / 1000) (q := 1 / 50) (e := 1 / 20) (α := 1 / 20) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨g, ?_⟩
  rw [half] at h; convert h using 2; norm_num

end AISafetyAtlas.Examples.Knowledge.HonestMisses

module

public import AISafetyAtlas.Control.NearlyGoodRegulator
public import AISafetyAtlas.Examples.Control.GoodRegulator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Nearly good regulators, in small cases

* `forgets_all` -- two equally likely states, seen exactly, and an agent that forgets what it saw. Its model error is `1 / 4`. So in some
  yes-or-no task it fails at least `1 / 6` more often, up to any small amount, and on average over the tasks it fails `1 / 8` more often.
* `forgets_all_entropy` -- in some task its outcome has an entropy that is higher by `log 3 / 24` nats, up to any small amount.
* `forgets_little` -- two signals that say almost the same: the chance of the state `1` is 45% or 55%. An agent that forgets which one it saw
  has a model error of `1 / 400`, and in every task it can keep each outcome within 5 points.
* `little_at_all` -- from its yes-or-no tasks alone one gets a weaker bound for every task.
-/

namespace AISafetyAtlas.Examples.Control.NearlyGoodRegulator

open AISafetyAtlas.Control.GoodRegulator AISafetyAtlas.Examples.Control.GoodRegulator Finset

/-- The memory of an agent that forgets everything. -/
@[expose] public def nothing (_ : Fin 2) : Unit := ()

public theorem forgets_all_error : modelError (seen coin) nothing {1} = 1 / 4 := by
  norm_num [modelError, post, on, mass, forget, nothing, seen, coin, Fin.sum_univ_two]

public theorem forgets_all {ε : ℝ} (h : ε < 1 / 6) :
    (∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1, ∃ π ∈ Policies (Fin 2) (Fin 2), ∀ σ ∈ Policies Unit (Fin 2),
      law (seen coin) (trial {1} u v) π 1 + ε < law (seen coin) (trial {1} u v) (σ ∘ nothing) 1) ∧
    ∫ b in (0 : ℝ)..1, (leastFail (forget (seen coin) nothing) {1} b (1 - b) - leastFail (seen coin) {1} b (1 - b)) = 1 / 8 := by
  refine ⟨?_, by rw [average_loss (joint_seen coin_mem).1, forgets_all_error]; norm_num⟩
  by_contra! a
  have := modelError_le_of_loss (joint_seen coin_mem) a
  rw [forgets_all_error] at this
  linarith

public theorem forgets_all_entropy {ε : ℝ} (h : ε < Real.log 3 / 24) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1, ∃ π ∈ Policies (Fin 2) (Fin 2), ∀ σ ∈ Policies Unit (Fin 2),
      entropy (law (seen coin) (trial {1} u v) π) + ε < entropy (law (seen coin) (trial {1} u v) (σ ∘ nothing)) := by
  by_contra! a
  have := modelError_le_of_entropy (joint_seen coin_mem) a
  have l : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [forgets_all_error, div_mul_eq_mul_div, le_div_iff₀ l] at this
  linarith

/-- Two equally likely signals. The state `1` has the chance 45% after the first and 55% after the second. -/
@[expose] public noncomputable def close (x s : Fin 2) : ℝ := if x = s then 11 / 40 else 9 / 40

public theorem joint_close : Joint close :=
  ⟨fun x s => by unfold close; split_ifs <;> norm_num, by norm_num [close, Fin.sum_univ_two]⟩

public theorem close_error (s : Fin 2) : modelError close nothing {s} = (1 / 20) ^ 2 := by
  fin_cases s <;> norm_num [modelError, post, on, mass, forget, nothing, close, Fin.sum_univ_two]

public theorem forgets_little {R Z : Type*} [Fintype R] [Nonempty R] [Fintype Z] {W : R → Fin 2 → Z → ℝ} (hW : Effects W)
    {π : Fin 2 → R → ℝ} (hπ : π ∈ Policies (Fin 2) R) :
    ∃ σ ∈ Policies Unit R, ∀ z, law close W (σ ∘ nothing) z ≤ law close W π z + 1 / 20 := by
  obtain ⟨σ, hσ, h⟩ := exists_law_le joint_close nothing hW hπ
  refine ⟨σ, hσ, fun z => (h z).trans_eq ?_⟩
  simp only [close_error, Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 20 by norm_num), Fin.sum_univ_two]
  norm_num

public theorem little_at_all {R Z : Type*} [Fintype R] [Nonempty R] [Fintype Z] {W : R → Fin 2 → Z → ℝ} (hW : Effects W)
    {π : Fin 2 → R → ℝ} (hπ : π ∈ Policies (Fin 2) R) :
    ∃ σ ∈ Policies Unit R, ∀ z, law close W (σ ∘ nothing) z ≤ law close W π z + Fintype.card (Fin 2) / 2 * √(3 / 2 * (1 / 20)) :=
  good_at_all joint_close (fun _ _ hu _ hv _ hπ' => by
    obtain ⟨σ, hσ, h⟩ := forgets_little (effects_trial hu.1 hu.2 hv.1 hv.2) hπ'
    exact ⟨σ, hσ, h 1⟩) hW hπ

end AISafetyAtlas.Examples.Control.NearlyGoodRegulator

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# What answers from outside can be worth, for every goal and every gain

A system does not know which goal holds. It receives an answer through a channel
and then chooses an output. How much better can it do than a system that receives
nothing?

`posteriorValue_le` says: at most `columnMass C` times better, where
`columnMass C`, the sum over answers of the largest probability any goal gives
that answer, depends on the channel alone. The bound holds for
**every** prior over goals and **every** nonnegative gain, so it can be read off
the channel before anyone says what the goals are or how outputs are scored.

* `columnMass_le_card`, `posteriorValue_le_card` -- a channel with `k` possible
  answers multiplies the value by at most `k`, so `b` yes-or-no answers multiply
  it by at most `2 ^ b` (`posteriorValue_le_two_pow`).
* `columnMass_const`, `posteriorValue_le_of_blind` -- a channel whose answers do
  not depend on the goal has `columnMass` `1` and buys nothing.
* `columnMass_le_of_noisy_bit` -- one bit that is wrong with probability between
  `p` and `1 - p` multiplies it by at most `2 * (1 - p)`. A bit that is always wrong is as good as
  one that is always right.
* `policyValue_le` -- the same for a system with private randomness, or one that
  chooses its questions from what it already knows: the channel may depend on the
  seed, and the bound takes the largest `columnMass` over seeds.

Questions chosen after hearing earlier answers are in `AISafetyAtlas.Control.AdaptiveQuestions`.

## Relation to `OversightBudget`

`AISafetyAtlas.Control.OversightBudget` bounds how much a monitoring channel
reduces the **entropy** of an outcome, by the channel's mutual information. That
is an average over the hazard's law, and by itself it says nothing about what an
outcome is worth. Here the quantity bounded is the expected gain itself, and the
price is that `columnMass` is a worst case over goals.

## Scope

The goal space is an arbitrary measure space, the answer and output types are
arbitrary, and the gain is any `ℝ≥0∞`-valued function. Values are in `ℝ≥0∞`, so
no integrability is assumed. Neither the channel nor the gain needs to be
measurable; without measurability the integrals are Mathlib's lower integrals.
The bound is an upper bound: a rich channel may still be worth nothing.

## Provenance

M. S. Alvim, K. Chatzikokolakis, C. Palamidessi and G. Smith, *Measuring
Information Leakage using Generalized Gain Functions*, IEEE CSF 2012, pp. 265-279,
Theorem 5.1:

> For any channel `C` and gain function `g`, `ML_g(C) ≤ ML(C)`.

By their Theorem 2.1 `ML(C)` is the logarithm of `∑_y max_x C[x, y]`, and their
proof establishes `V_g(π, C) ≤ 2 ^ ML(C) * V_g(π)`, which is `posteriorValue_le`.
Print has finite secrets, answers and guesses, and gains in `[0, 1]`; here none of
the three need be finite and the gain may be unbounded. Print reads the inequality as a
bound on what an adversary learns about a secret; here the receiver is the system
being steered and the secret is what its principal wants. Print's logarithmic form
and its Theorem 2.1 are not stated here.
-/

namespace AISafetyAtlas.Control.AnswerBudget

open MeasureTheory
open scoped ENNReal

universe u v w x

variable {Goal : Type u} {Ans : Type v} {Out : Type w}

/-- The best expected gain of a system that receives no answer. -/
@[expose] public noncomputable def priorValue [MeasurableSpace Goal] (π : Measure Goal) (gain : Out → Goal → ℝ≥0∞) :
    ℝ≥0∞ :=
  ⨆ o, ∫⁻ g, gain o g ∂π

/-- The best expected gain of a system that receives an answer `a`, with
probability `C g a` when the goal is `g`, and then chooses its output. -/
@[expose] public noncomputable def posteriorValue [MeasurableSpace Goal] (π : Measure Goal)
    (C : Goal → Ans → ℝ≥0∞) (gain : Out → Goal → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, ⨆ o, ∫⁻ g, C g a * gain o g ∂π

/-- The sum over answers of the largest probability any goal gives that answer.
Its logarithm is Alvim et al.'s min-capacity. -/
@[expose] public noncomputable def columnMass (C : Goal → Ans → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, ⨆ g, C g a

/-- One answer: scaling the prior by a column scales the best gain by at most the
column's largest entry. -/
public theorem iSup_lintegral_mul_le [MeasurableSpace Goal] (π : Measure Goal) (c : Goal → ℝ≥0∞) (hc : ∀ g, c g ≤ 1)
    (gain : Out → Goal → ℝ≥0∞) :
    ⨆ o, ∫⁻ g, c g * gain o g ∂π ≤ (⨆ g, c g) * priorValue π gain := by
  have hfin : ⨆ g, c g ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le hc)
  refine iSup_le fun o => ?_
  calc ∫⁻ g, c g * gain o g ∂π
      ≤ ∫⁻ g, (⨆ g, c g) * gain o g ∂π :=
        lintegral_mono fun g => mul_le_mul_left (le_iSup c g) _
    _ = (⨆ g, c g) * ∫⁻ g, gain o g ∂π := lintegral_const_mul' _ _ hfin
    _ ≤ (⨆ g, c g) * priorValue π gain :=
        mul_le_mul_right (le_iSup (fun o => ∫⁻ g, gain o g ∂π) o) _

/-- **Answers multiply value by at most `columnMass`**, whatever the prior and
whatever the gain. -/
public theorem posteriorValue_le [MeasurableSpace Goal] (π : Measure Goal) (C : Goal → Ans → ℝ≥0∞)
    (hC : ∀ g a, C g a ≤ 1) (gain : Out → Goal → ℝ≥0∞) :
    posteriorValue π C gain ≤ columnMass C * priorValue π gain := by
  rw [posteriorValue, columnMass, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun a => iSup_lintegral_mul_le π _ (fun g => hC g a) gain

/-- A channel with finitely many answers has `columnMass` at most their number. -/
public theorem columnMass_le_card [Fintype Ans] (C : Goal → Ans → ℝ≥0∞) (hC : ∀ g a, C g a ≤ 1) :
    columnMass C ≤ Fintype.card Ans := by
  rw [columnMass, tsum_fintype]
  calc ∑ a, ⨆ g, C g a ≤ ∑ _a : Ans, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun a _ => iSup_le fun g => hC g a
    _ = Fintype.card Ans := by simp

/-- **`k` possible answers multiply value by at most `k`.** -/
public theorem posteriorValue_le_card [Fintype Ans] [MeasurableSpace Goal] (π : Measure Goal) (C : Goal → Ans → ℝ≥0∞)
    (hC : ∀ g a, C g a ≤ 1) (gain : Out → Goal → ℝ≥0∞) :
    posteriorValue π C gain ≤ Fintype.card Ans * priorValue π gain :=
  (posteriorValue_le π C hC gain).trans (mul_le_mul_left (columnMass_le_card C hC) _)

/-- **`b` yes-or-no answers multiply value by at most `2 ^ b`.** -/
public theorem posteriorValue_le_two_pow [MeasurableSpace Goal] (b : ℕ) (π : Measure Goal)
    (C : Goal → (Fin b → Bool) → ℝ≥0∞) (hC : ∀ g a, C g a ≤ 1) (gain : Out → Goal → ℝ≥0∞) :
    posteriorValue π C gain ≤ 2 ^ b * priorValue π gain := by
  simpa using posteriorValue_le_card π C hC gain

/-- A channel whose answers do not depend on the goal has `columnMass` equal to
the total mass of its answer law. -/
public theorem columnMass_const [Nonempty Goal] (c : Ans → ℝ≥0∞) :
    columnMass (fun _ : Goal => c) = ∑' a, c a := by
  simp [columnMass]

/-- **A channel that ignores the goal buys nothing.** -/
public theorem posteriorValue_le_of_blind [Nonempty Goal] [MeasurableSpace Goal] (π : Measure Goal) (c : Ans → ℝ≥0∞)
    (hc : ∑' a, c a = 1) (gain : Out → Goal → ℝ≥0∞) :
    posteriorValue π (fun _ => c) gain ≤ priorValue π gain := by
  have h := posteriorValue_le π (fun _ : Goal => c)
    (fun _ a => (ENNReal.le_tsum a).trans hc.le) gain
  rwa [columnMass_const, hc, one_mul] at h

/-- **A noisy bit.** If neither answer is ever given with probability above
`1 - p`, the bit multiplies value by at most `2 * (1 - p)`: by `2` when it is
never wrong, and by `1` when it is a fair coin. -/
public theorem columnMass_le_of_noisy_bit (C : Goal → Bool → ℝ≥0∞) (p : ℝ≥0∞)
    (hC : ∀ g a, C g a ≤ 1 - p) : columnMass C ≤ 2 * (1 - p) := by
  rw [columnMass, tsum_fintype, Fintype.sum_bool, two_mul]
  exact add_le_add (iSup_le fun g => hC g true) (iSup_le fun g => hC g false)

/-- The expected gain of a system with private seed `r`, drawn from `ρ`
independently of the goal, whose answer channel `C r` may depend on the seed and
whose output is `out r a`. -/
@[expose] public noncomputable def policyValue [MeasurableSpace Goal] {Seed : Type x}
    [MeasurableSpace Seed]
    (ρ : Measure Seed) (π : Measure Goal) (C : Seed → Goal → Ans → ℝ≥0∞)
    (gain : Out → Goal → ℝ≥0∞) (out : Seed → Ans → Out) : ℝ≥0∞ :=
  ∫⁻ r, ∑' a, ∫⁻ g, C r g a * gain (out r a) g ∂π ∂ρ

/-- **Private randomness does not help.** A system that
draws a seed, asks questions chosen from it, and answers from the seed and the
transcript gains at most `M` times what a blind system can, if every seed's
channel has `columnMass` at most `M`. -/
public theorem policyValue_le [MeasurableSpace Goal] {Seed : Type x} [MeasurableSpace Seed]
    (ρ : Measure Seed) [IsProbabilityMeasure ρ] (π : Measure Goal) (C : Seed → Goal → Ans → ℝ≥0∞) (hC : ∀ r g a, C r g a ≤ 1)
    (gain : Out → Goal → ℝ≥0∞) (out : Seed → Ans → Out) {M : ℝ≥0∞}
    (hM : ∀ r, columnMass (C r) ≤ M) :
    policyValue ρ π C gain out ≤ M * priorValue π gain := by
  calc policyValue ρ π C gain out
      ≤ ∫⁻ _r, M * priorValue π gain ∂ρ := lintegral_mono fun r => by
        calc ∑' a, ∫⁻ g, C r g a * gain (out r a) g ∂π
            ≤ posteriorValue π (C r) gain := ENNReal.tsum_le_tsum fun a =>
              le_iSup (fun o => ∫⁻ g, C r g a * gain o g ∂π) (out r a)
          _ ≤ columnMass (C r) * priorValue π gain := posteriorValue_le π (C r) (hC r) gain
          _ ≤ M * priorValue π gain := mul_le_mul_left (hM r) _
    _ = M * priorValue π gain := by simp

end AISafetyAtlas.Control.AnswerBudget

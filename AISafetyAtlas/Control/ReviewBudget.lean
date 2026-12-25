module

public import AISafetyAtlas.Control.AdaptiveQuestions

/-!
# How much review can pay for itself

An overseer buys answers about a goal it does not know, at price `k` each. It chooses each question
after seeing the earlier answers, and decides as it goes whether to ask another. Each answer carries
at most `c` units of information about the goal. How many answers are worth buying?

The gain is a number in `[0, 1]`, so `k` is the price of one answer as a share of what is at stake.
Paying `k` per answer is compared with the best fixed output, chosen with no answers.

* `exists_blind_integral_ge_of_asked` -- with `m` answers bought on average, the overseer does at
  most `√(m * c / 2)` better.
* `exists_blind_net_gain_le` -- after paying for the answers it does at most `c / (8 * k)` better,
  however many it buys.
* `exists_blind_net_gain_nonpos` -- if it buys `c / (2 * k ^ 2)` answers or more on average, some
  fixed output does at least as well, after paying.
* `success_mul_log_le_of_asked` -- if no fixed output succeeds with probability above `q`, success
  `s` needs `s * log (1 / q) ≤ m * c + log 2`.

All rest on `klDiv_law_le_expectedAsked`: the divergence of the whole exchange is at most `c` times
the expected number of answers bought.

Both constants are best possible: `eighth_is_sharp` and `half_is_sharp` in the example module
`AISafetyAtlas.Examples.Control.ReviewBudget`.

## When this helps

A gain in `[0, 1]` can never pay for more than `1 / k` answers. The bound `c / (2 * k ^ 2)` is below
that exactly when `c < 2 * k`, so it says something new when answers are weak or dear. For a
yes-or-no answer that is right with probability `1 / 2 + ε`, `c` is about `2 * ε ^ 2`.

## Scope

An exchange has a longest possible length `n`, and `S j` is the set of histories after which the
overseer buys an answer in round `j`; elsewhere the round must say nothing about the goal. The price
is the same for every answer. The bounds are ceilings: they say when review cannot pay, not when it
does, and they count only the gain from this one decision. What an answer carries must be bounded for
every goal and every history.

## Provenance

`klDiv_law_le_expectedAsked` is the chain rule of `klDiv_law_le`, counted by the answers bought. The
first bound is `exists_blind_integral_ge`, after A. Xu and M. Raginsky, NeurIPS 2017, Lemma 1. The two
bounds after paying follow from it by completing a square; no printed source is cited for them.
-/

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace AISafetyAtlas.Control.ReviewBudget

open AISafetyAtlas.Control.AdaptiveQuestions

variable {G A : Type*} [MeasurableSpace G] [MeasurableSpace A] {π : Measure G}
  [IsProbabilityMeasure π] {answer : ∀ n, Kernel (G × Answers A n) A}
  {blind : ∀ n, Kernel (Answers A n) A} [∀ n, IsMarkovKernel (answer n)]
  [∀ n, IsMarkovKernel (blind n)] {S : ∀ n, Set (Answers A n)}

/-- The expected number of answers bought in `n` rounds, when round `j` buys one exactly after the
histories in `S j`. -/
@[expose] public noncomputable def expectedAsked (π : Measure G)
    (answer : ∀ n, Kernel (G × Answers A n) A) (S : ∀ n, Set (Answers A n)) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (law π answer j).real {p | p.2 ∈ S j}

omit [IsProbabilityMeasure π] [∀ n, IsMarkovKernel (answer n)] in
/-- The expected number of answers is not negative. -/
public theorem expectedAsked_nonneg (n : ℕ) : 0 ≤ expectedAsked π answer S n :=
  Finset.sum_nonneg fun _ _ => measureReal_nonneg

/-- At most one answer is bought in each round. -/
public theorem expectedAsked_le (n : ℕ) : expectedAsked π answer S n ≤ n :=
  (Finset.sum_le_sum fun _ _ => measureReal_le_one).trans (by simp)

/-- An overseer that always asks buys `n` answers. -/
public theorem expectedAsked_univ (n : ℕ) :
    expectedAsked π answer (fun _ => Set.univ) n = n := by
  simp [expectedAsked]

/-- **Information is paid for by the answer.** If an answer that is bought diverges by at most `c`
from a law that does not know the goal, and a round in which none is bought says nothing about the
goal, the whole exchange diverges by at most `c` times the expected number of answers bought. -/
public theorem klDiv_law_le_expectedAsked [MeasurableSpace.CountablyGenerated A]
    (hS : ∀ n, MeasurableSet (S n)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ n g, ∀ h ∈ S n, klDiv (answer n (g, h)) (blind n h) ≤ ENNReal.ofReal c)
    (hn : ∀ n g, ∀ h ∉ S n, answer n (g, h) = blind n h) (n : ℕ) :
    klDiv (law π answer n) (π.prod (blindLaw blind n))
      ≤ ENNReal.ofReal (expectedAsked π answer S n * c) := by
  have hSm : ∀ n, MeasurableSet {p : G × Answers A n | p.2 ∈ S n} := fun n => measurable_snd (hS n)
  induction n with
  | zero =>
    have : law π answer 0 = π.prod (blindLaw blind 0) := (Measure.prod_dirac _).symm
    rw [this, klDiv_self]
    exact zero_le
  | succ n ih =>
    refine (klDiv_law_succ_le n).trans ?_
    have hstep : ∫⁻ p, klDiv (answer n p) (blind n p.2) ∂law π answer n
        ≤ ENNReal.ofReal ((law π answer n).real {p | p.2 ∈ S n} * c) := by
      calc ∫⁻ p, klDiv (answer n p) (blind n p.2) ∂law π answer n
          ≤ ∫⁻ p, {p : G × Answers A n | p.2 ∈ S n}.indicator (fun _ => ENNReal.ofReal c) p
              ∂law π answer n := lintegral_mono fun p => by
            by_cases hp : p.2 ∈ S n
            · rw [Set.indicator_of_mem (by exact hp)]
              exact hc n p.1 p.2 hp
            · rw [hn n p.1 p.2 hp, klDiv_self]
              exact zero_le
        _ = ENNReal.ofReal ((law π answer n).real {p | p.2 ∈ S n} * c) := by
          rw [lintegral_indicator_const (hSm n), ENNReal.ofReal_mul measureReal_nonneg,
            ofReal_measureReal, mul_comm]
    have hsum : expectedAsked π answer S (n + 1)
        = expectedAsked π answer S n + (law π answer n).real {p | p.2 ∈ S n} :=
      Finset.sum_range_succ _ _
    rw [hsum, add_mul, ENNReal.ofReal_add (mul_nonneg (expectedAsked_nonneg n) hc0)
      (mul_nonneg measureReal_nonneg hc0)]
    exact add_le_add ih hstep

/-- **What answers bought as you go are worth.** For gains in `[0, 1]`, some fixed output does at most
`√(m * c / 2)` worse than the best use of the answers, with `m` the expected number bought. -/
public theorem exists_blind_integral_ge_of_asked [MeasurableSpace.CountablyGenerated A] {O : Type*}
    (hS : ∀ n, MeasurableSet (S n)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ n g, ∀ h ∈ S n, klDiv (answer n (g, h)) (blind n h) ≤ ENNReal.ofReal c)
    (hn : ∀ n g, ∀ h ∉ S n, answer n (g, h) = blind n h) (n : ℕ)
    {gain : O → G → ℝ} {act : Answers A n → O}
    (hm : Measurable fun p : G × Answers A n => gain (act p.2) p.1)
    (h0 : ∀ o g, 0 ≤ gain o g) (h1 : ∀ o g, gain o g ≤ 1) :
    ∃ o, ∫ p, gain (act p.2) p.1 ∂law π answer n
      ≤ ∫ g, gain o g ∂π + √(expectedAsked π answer S n * c / 2) :=
  AISafetyAtlas.InformationTheory.exists_blind_integral_ge (Q := blindLaw blind n) hm h0 h1
    (klDiv_law_le_expectedAsked hS hc0 hc hn n)

/-- **Review is worth at most `c / (8 * k)` after paying for it.** `k` is the price of one answer, as
a share of the stakes, and `c` the information it carries at most. The bound does not mention how
many answers are bought, or how the questions are chosen. -/
public theorem exists_blind_net_gain_le [MeasurableSpace.CountablyGenerated A] {O : Type*}
    (hS : ∀ n, MeasurableSet (S n)) {c k : ℝ} (hc0 : 0 ≤ c) (hk : 0 < k)
    (hc : ∀ n g, ∀ h ∈ S n, klDiv (answer n (g, h)) (blind n h) ≤ ENNReal.ofReal c)
    (hn : ∀ n g, ∀ h ∉ S n, answer n (g, h) = blind n h) (n : ℕ)
    {gain : O → G → ℝ} {act : Answers A n → O}
    (hm : Measurable fun p : G × Answers A n => gain (act p.2) p.1)
    (h0 : ∀ o g, 0 ≤ gain o g) (h1 : ∀ o g, gain o g ≤ 1) :
    ∃ o, ∫ p, gain (act p.2) p.1 ∂law π answer n - k * expectedAsked π answer S n
      ≤ ∫ g, gain o g ∂π + c / (8 * k) := by
  obtain ⟨o, ho⟩ := exists_blind_integral_ge_of_asked (π := π) hS hc0 hc hn n hm h0 h1
  refine ⟨o, ?_⟩
  set m := expectedAsked π answer S n
  have hm0 : 0 ≤ m := expectedAsked_nonneg n
  have hsq : √(m * c / 2) ≤ k * m + c / (8 * k) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : m * c / 2 = 4 * (k * m) * (c / (8 * k)) := by field_simp; ring
    nlinarith [sq_nonneg (k * m - c / (8 * k))]
  linarith

/-- **Buying `c / (2 * k ^ 2)` answers or more cannot pay.** Some fixed output, chosen with no
answers at all, does at least as well once the answers are paid for. -/
public theorem exists_blind_net_gain_nonpos [MeasurableSpace.CountablyGenerated A] {O : Type*}
    (hS : ∀ n, MeasurableSet (S n)) {c k : ℝ} (hc0 : 0 ≤ c) (hk : 0 < k)
    (hc : ∀ n g, ∀ h ∈ S n, klDiv (answer n (g, h)) (blind n h) ≤ ENNReal.ofReal c)
    (hn : ∀ n g, ∀ h ∉ S n, answer n (g, h) = blind n h) {n : ℕ}
    (hmany : c / (2 * k ^ 2) ≤ expectedAsked π answer S n)
    {gain : O → G → ℝ} {act : Answers A n → O}
    (hm : Measurable fun p : G × Answers A n => gain (act p.2) p.1)
    (h0 : ∀ o g, 0 ≤ gain o g) (h1 : ∀ o g, gain o g ≤ 1) :
    ∃ o, ∫ p, gain (act p.2) p.1 ∂law π answer n - k * expectedAsked π answer S n
      ≤ ∫ g, gain o g ∂π := by
  obtain ⟨o, ho⟩ := exists_blind_integral_ge_of_asked (π := π) hS hc0 hc hn n hm h0 h1
  refine ⟨o, ?_⟩
  set m := expectedAsked π answer S n
  have hm0 : 0 ≤ m := expectedAsked_nonneg n
  rw [div_le_iff₀ (by positivity)] at hmany
  have hsq : √(m * c / 2) ≤ k * m :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left hmany hm0]⟩
  linarith

/-- **How many answers a rare success takes, on average.** If every fixed output succeeds with
probability at most `q`, then success, times `log (1 / q)`, is at most `c` times the expected number
of answers bought, plus `log 2`. -/
public theorem success_mul_log_le_of_asked [MeasurableSpace.CountablyGenerated A] {O : Type*}
    (hS : ∀ n, MeasurableSet (S n)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ n g, ∀ h ∈ S n, klDiv (answer n (g, h)) (blind n h) ≤ ENNReal.ofReal c)
    (hn : ∀ n g, ∀ h ∉ S n, answer n (g, h) = blind n h) (n : ℕ)
    {good : O → G → Prop} {act : Answers A n → O}
    (hm : MeasurableSet {p : G × Answers A n | good (act p.2) p.1}) {q : ℝ} (hq : 0 < q)
    (hblind : ∀ o, π.real {g | good o g} ≤ q) :
    (law π answer n).real {p | good (act p.2) p.1} * Real.log (1 / q)
      ≤ expectedAsked π answer S n * c + Real.log 2 :=
  AISafetyAtlas.InformationTheory.success_mul_log_le (Q := blindLaw blind n) hm hq hblind
    (mul_nonneg (expectedAsked_nonneg n) hc0) (klDiv_law_le_expectedAsked hS hc0 hc hn n)

end AISafetyAtlas.Control.ReviewBudget

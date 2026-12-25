module

public import AISafetyAtlas.Control.AnswerBudget
public import AISafetyAtlas.InformationTheory.ValueOfInformation
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import PaperLib.Compat.KullbackLeibler
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Questions chosen as the answers come in

An overseer answers a system's questions about what is wanted. The system picks each question after
hearing the earlier answers, and may stop when it likes. `AnswerBudget` bounds what one channel is
worth. Here the whole exchange is one channel, and its worth is bounded question by question.

**Multiplying the best gain.** `Protocol` is a tree of questions.

* `Protocol.columnMass_transcript_le` -- the exchange has `columnMass` at most the product of its
  questions', along the worst path of answers.
* `Protocol.posteriorValue_transcript_le` -- `b` questions of `columnMass` at most `M` multiply the
  best expected gain by at most `M ^ b`, for every prior and every gain.
* `Protocol.posteriorValue_transcript_le_noisy_bits` -- so `b` yes-or-no answers, each wrong with
  probability between `p` and `1 - p`, multiply it by at most `(2 * (1 - p)) ^ b`. Choosing questions as the
  answers come in does not beat this.

**Adding to the best gain.** `law` runs `n` rounds in which the answer's law may depend on the goal
and on all earlier answers.

* `klDiv_law_le` -- if each answer's law diverges by at most `c` from one that does not know the
  goal, the whole exchange diverges by at most `n * c`.
* `exists_blind_integral_ge_of_rounds` -- for gains in `[0, 1]`, the exchange is worth at most
  `√(n * c / 2)` more than some fixed output.
* `success_mul_log_le_of_rounds` -- if no fixed output succeeds with probability above `q`, success
  `s` needs `s * log (1 / q) ≤ n * c + log 2`: about `log (1 / q) / c` answers for reliable success.
* `klDiv_fairCoin` -- for a yes-or-no answer that is wrong with probability `p`, `c` is
  `log 2 - h(p)`, Shannon's capacity of that answer.

The two kinds of bound differ. The first holds for unbounded gains and is attained by one and by two
truthful bits (`AISafetyAtlas.Examples.Control.AdaptiveQuestions`).
The second is much smaller for unreliable answers: at `p = 1/2 - ε` the factor `2 * (1 - p)` is
`1 + 2ε`, while `c` is of order `ε ^ 2`, so about `1 / ε ^ 2` answers are needed.

## Scope

The goal does not change during the exchange, and the bound on each answer must hold for every goal
and every history. What the system knew beforehand belongs in the prior. The bounds are upper bounds.
That about `log (1 / q) / c` answers can also be enough is Shannon's coding theorem, not proved here.

## Provenance

The steps are standard. The product rule extends `posteriorValue_le`, which is Theorem 5.1 of Alvim
et al. 2012, to exchanges. D. Mestel, *Quantifying information flow in interactive systems*, IEEE CSF
2019, section II, treats an exchange as one channel whose input is a strategy. `klDiv_law_le` is the counterpart of T. M. Cover and J. A. Thomas, *Elements
of Information Theory*, 2nd ed., Theorem 7.12.1: feedback does not increase capacity.
-/

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace AISafetyAtlas.Control.AdaptiveQuestions

open AISafetyAtlas.Control.AnswerBudget

universe u v

section Protocol

variable {Goal : Type u} {Ans : Type v}

/-- A plan for asking questions. Either stop, or ask a question -- `C g a` is the probability of
answer `a` when the goal is `g` -- and go on with a plan that may depend on the answer. -/
public inductive Protocol (Goal : Type u) (Ans : Type v) : Type (max u v)
  | done : Protocol Goal Ans
  | ask (C : Goal → Ans → ℝ≥0∞) (next : Ans → Protocol Goal Ans) : Protocol Goal Ans

namespace Protocol

/-- The probability that the plan produces a given list of answers when the goal is `g`. -/
@[expose] public noncomputable def transcript : Protocol Goal Ans → Goal → List Ans → ℝ≥0∞
  | done, _, [] => 1
  | done, _, _ :: _ => 0
  | ask _ _, _, [] => 0
  | ask C next, g, a :: t => C g a * (next a).transcript g t

/-- The product of the `columnMass` of the questions along the worst path of answers. -/
@[expose] public noncomputable def factor : Protocol Goal Ans → ℝ≥0∞
  | done => 1
  | ask C next => columnMass C * ⨆ a, (next a).factor

/-- At most `b` questions are asked, whatever the answers. -/
@[expose] public def AtMost : ℕ → Protocol Goal Ans → Prop
  | _, done => True
  | 0, ask _ _ => False
  | b + 1, ask _ next => ∀ a, AtMost b (next a)

/-- Every question the plan may reach satisfies `p`. -/
@[expose] public def Every (p : (Goal → Ans → ℝ≥0∞) → Prop) : Protocol Goal Ans → Prop
  | done => True
  | ask C next => p C ∧ ∀ a, Every p (next a)

/-- A sum over lists splits off the empty list. -/
private theorem tsum_list (f : List Ans → ℝ≥0∞) :
    ∑' t, f t = f [] + ∑' a, ∑' t, f (a :: t) := by
  let e : Option (Ans × List Ans) ≃ List Ans :=
    { toFun := fun o => o.elim [] fun p => p.1 :: p.2
      invFun := fun l => match l with
        | [] => none
        | a :: t => some (a, t)
      left_inv := by rintro (_ | ⟨a, t⟩) <;> rfl
      right_inv := by rintro (_ | ⟨a, t⟩) <;> rfl }
  rw [← e.tsum_eq, ← (Equiv.optionEquivSumPUnit.{0} (Ans × List Ans)).symm.tsum_eq,
    ENNReal.summable.tsum_sum ENNReal.summable, add_comm]
  simp [e, ENNReal.tsum_prod']

/-- If every question's answers have total probability one, so do the transcripts. -/
public theorem tsum_transcript {P : Protocol Goal Ans} (hP : P.Every fun C => ∀ g, ∑' a, C g a = 1)
    (g : Goal) : ∑' t, P.transcript g t = 1 := by
  induction P with
  | done => rw [tsum_list]; simp [transcript]
  | ask C next ih =>
    rw [tsum_list]
    simp only [transcript, zero_add, ENNReal.tsum_mul_left]
    simp [ih _ (hP.2 _), hP.1 g]

/-- No transcript has probability above one, if no answer has. -/
public theorem transcript_le_one {P : Protocol Goal Ans} (hP : P.Every fun C => ∀ g a, C g a ≤ 1)
    (g : Goal) (t : List Ans) : P.transcript g t ≤ 1 := by
  induction P generalizing t with
  | done => cases t <;> simp [transcript]
  | ask C next ih =>
    cases t with
    | nil => simp [transcript]
    | cons a t => exact mul_le_one' (hP.1 g a) (ih a (hP.2 a) t)

/-- **The whole exchange is one channel**, and its `columnMass` is at most the product along the
worst path. -/
public theorem columnMass_transcript_le (P : Protocol Goal Ans) :
    columnMass P.transcript ≤ P.factor := by
  induction P with
  | done =>
    rw [columnMass, tsum_list]
    simp only [transcript, factor]
    simp
  | ask C next ih =>
    rw [columnMass, tsum_list, factor, columnMass, ← ENNReal.tsum_mul_right]
    simp only [transcript, ENNReal.iSup_zero, zero_add]
    refine ENNReal.tsum_le_tsum fun a => ?_
    calc ∑' t, ⨆ g, C g a * (next a).transcript g t
        ≤ ∑' t, (⨆ g, C g a) * ⨆ g, (next a).transcript g t :=
          ENNReal.tsum_le_tsum fun t => iSup_le fun g =>
            mul_le_mul' (le_iSup (fun g => C g a) g) (le_iSup (fun g => (next a).transcript g t) g)
      _ = (⨆ g, C g a) * columnMass (next a).transcript := by rw [ENNReal.tsum_mul_left, columnMass]
      _ ≤ (⨆ g, C g a) * ⨆ a, (next a).factor :=
          mul_le_mul_right ((ih a).trans (le_iSup (fun a => (next a).factor) a)) _

/-- At most `b` questions, each of `columnMass` at most `M`. -/
public theorem factor_le_pow {P : Protocol Goal Ans} {M : ℝ≥0∞} (hM : 1 ≤ M)
    (hP : P.Every fun C => columnMass C ≤ M) {b : ℕ} (hb : P.AtMost b) : P.factor ≤ M ^ b := by
  induction P generalizing b with
  | done => exact one_le_pow₀ hM
  | ask C next ih =>
    cases b with
    | zero => exact hb.elim
    | succ b =>
      rw [factor, pow_succ']
      exact mul_le_mul' hP.1 (iSup_le fun a => ih a (hP.2 a) (hb a))

/-- **Adaptive questions.** With at most `b` questions, each of `columnMass` at most `M`, chosen as
the answers come in, the best expected gain is at most `M ^ b` times what a blind system gets. -/
public theorem posteriorValue_transcript_le [MeasurableSpace Goal] {Out : Type*} (π : Measure Goal)
    (gain : Out → Goal → ℝ≥0∞) {P : Protocol Goal Ans} (h1 : P.Every fun C => ∀ g a, C g a ≤ 1)
    {M : ℝ≥0∞} (hM : 1 ≤ M) (hP : P.Every fun C => columnMass C ≤ M) {b : ℕ} (hb : P.AtMost b) :
    posteriorValue π P.transcript gain ≤ M ^ b * priorValue π gain :=
  (posteriorValue_le π _ (transcript_le_one h1) gain).trans
    (mul_le_mul_left ((columnMass_transcript_le P).trans (factor_le_pow hM hP hb)) _)

/-- A property of all questions passes to any weaker one. -/
public theorem Every.imp {p q : (Goal → Ans → ℝ≥0∞) → Prop} (h : ∀ C, p C → q C)
    {P : Protocol Goal Ans} (hP : P.Every p) : P.Every q := by
  induction P with
  | done => trivial
  | ask C next ih => exact ⟨h C hP.1, fun a => ih a (hP.2 a)⟩

/-- **`b` noisy yes-or-no answers, each question chosen after seeing the earlier answers.** -/
public theorem posteriorValue_transcript_le_noisy_bits [MeasurableSpace Goal] {Out : Type*}
    (π : Measure Goal) (gain : Out → Goal → ℝ≥0∞) {P : Protocol Goal Bool} {p : ℝ≥0∞}
    (hp : p ≤ 2⁻¹) (hP : P.Every fun C => ∀ g a, C g a ≤ 1 - p) {b : ℕ} (hb : P.AtMost b) :
    posteriorValue π P.transcript gain ≤ (2 * (1 - p)) ^ b * priorValue π gain := by
  refine posteriorValue_transcript_le π gain (hP.imp fun C h g a => (h g a).trans tsub_le_self) ?_
    (hP.imp fun C h => columnMass_le_of_noisy_bit C p h) hb
  calc (1 : ℝ≥0∞) = 2 * (1 - 2⁻¹) := by
        rw [ENNReal.one_sub_inv_two, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    _ ≤ 2 * (1 - p) := by gcongr

end Protocol

end Protocol

section Rounds

variable {G A : Type*} [MeasurableSpace G] [MeasurableSpace A]

/-- The answers received in `n` rounds. -/
@[expose] public def Answers (A : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => Answers A n × A

/-- Measurable sets of answer sequences are generated round by round. -/
public instance instMeasurableSpaceAnswers : ∀ n, MeasurableSpace (Answers A n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n + 1 => @Prod.instMeasurableSpace _ _ (instMeasurableSpaceAnswers n) _

/-- The law of goal and answers after `n` rounds. In round `k` the answer is drawn from
`answer k (g, h)`, where `g` is the goal and `h` the answers so far, so the question may depend on
`h`. -/
@[expose] public noncomputable def law (π : Measure G)
    (answer : ∀ n, Kernel (G × Answers A n) A) : ∀ n, Measure (G × Answers A n)
  | 0 => π.map fun g => (g, PUnit.unit)
  | n + 1 => (law π answer n ⊗ₘ answer n).map fun p => (p.1.1, (p.1.2, p.2))

/-- The law of the answers when round `k` is drawn from `blind k h`, without the goal. -/
@[expose] public noncomputable def blindLaw (blind : ∀ n, Kernel (Answers A n) A) :
    ∀ n, Measure (Answers A n)
  | 0 => Measure.dirac PUnit.unit
  | n + 1 => blindLaw blind n ⊗ₘ blind n

variable {π : Measure G} [IsProbabilityMeasure π] {answer : ∀ n, Kernel (G × Answers A n) A}
  {blind : ∀ n, Kernel (Answers A n) A} [∀ n, IsMarkovKernel (answer n)]
  [∀ n, IsMarkovKernel (blind n)]

omit [∀ n, IsMarkovKernel (blind n)] in
/-- The law of goal and answers is a probability measure. -/
public instance isProbabilityMeasure_law (n : ℕ) : IsProbabilityMeasure (law π answer n) := by
  induction n with
  | zero =>
    exact Measure.isProbabilityMeasure_map (measurable_id.prodMk measurable_const).aemeasurable
  | succ n ih =>
    exact Measure.isProbabilityMeasure_map (Measurable.aemeasurable
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

omit [MeasurableSpace G] in
/-- The law of the answers drawn without the goal is a probability measure. -/
public instance isProbabilityMeasure_blindLaw (n : ℕ) : IsProbabilityMeasure (blindLaw blind n) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
    exact inferInstanceAs (IsProbabilityMeasure (blindLaw blind n ⊗ₘ blind n))

/-- Regrouping `((g, h), a)` as `(g, (h, a))` takes the goal-free law to the goal-free law. -/
private theorem map_blindLaw (n : ℕ) :
    ((π.prod (blindLaw blind n)) ⊗ₘ Kernel.prodMkLeft G (blind n)).map
      (fun p => (p.1.1, (p.1.2, p.2))) = π.prod (blindLaw blind n ⊗ₘ blind n) := by
  have hm : Measurable fun p : (G × Answers A n) × A => (p.1.1, (p.1.2, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfm : Measurable fun p : (G × Answers A n) × A => f (p.1.1, (p.1.2, p.2)) := hf.comp hm
  rw [lintegral_map hf hm, Measure.lintegral_compProd hfm,
    lintegral_prod _ hfm.lintegral_kernel_prod_right'.aemeasurable,
    lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun g => ?_
  exact (Measure.lintegral_compProd (hf.comp measurable_prodMk_left)).symm

/-- **One more round.** The divergence from the goal-free law grows by the average divergence of the
new answer. -/
public theorem klDiv_law_succ_le [MeasurableSpace.CountablyGenerated A] (n : ℕ) :
    klDiv (law π answer (n + 1)) (π.prod (blindLaw blind (n + 1)))
      ≤ klDiv (law π answer n) (π.prod (blindLaw blind n))
        + ∫⁻ p, klDiv (answer n p) (blind n p.2) ∂law π answer n := by
  have hm : Measurable fun p : (G × Answers A n) × A => (p.1.1, (p.1.2, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  change klDiv ((law π answer n ⊗ₘ answer n).map fun p => (p.1.1, (p.1.2, p.2)))
    (π.prod (blindLaw blind n ⊗ₘ blind n)) ≤ _
  rw [← map_blindLaw n]
  exact (klDiv_map_le _ _ hm).trans_eq TauCeti.klDiv_compProd_eq_add_lintegral

/-- **Divergence adds up over rounds, however the questions are chosen.** If in every round, for
every goal and every history, the answer's law diverges by at most `c` from a law that does not
know the goal, then after `n` rounds the law of goal and answers diverges by at most `n * c` from
one in which the answers do not depend on the goal. -/
public theorem klDiv_law_le [MeasurableSpace.CountablyGenerated A] {c : ℝ≥0∞}
    (hc : ∀ n g h, klDiv (answer n (g, h)) (blind n h) ≤ c) (n : ℕ) :
    klDiv (law π answer n) (π.prod (blindLaw blind n)) ≤ n * c := by
  induction n with
  | zero =>
    have : law π answer 0 = π.prod (blindLaw blind 0) := (Measure.prod_dirac _).symm
    rw [this, klDiv_self]
    exact zero_le
  | succ n ih =>
    calc klDiv (law π answer (n + 1)) (π.prod (blindLaw blind (n + 1)))
        ≤ n * c + ∫⁻ _p, c ∂law π answer n := (klDiv_law_succ_le n).trans
          (add_le_add ih (lintegral_mono fun p => hc n p.1 p.2))
      _ = (n + 1 : ℕ) * c := by simp [add_mul]

/-- **What `n` noisy answers are worth, by Shannon's measure.** For gains in `[0, 1]`, however the
questions are chosen and the answers used, some fixed output does at most `√(n * c / 2)` worse. -/
public theorem exists_blind_integral_ge_of_rounds [MeasurableSpace.CountablyGenerated A] {O : Type*}
    {c : ℝ} (hc : ∀ n g h, klDiv (answer n (g, h)) (blind n h) ≤ ENNReal.ofReal c) (n : ℕ)
    {gain : O → G → ℝ} {act : Answers A n → O}
    (hm : Measurable fun p : G × Answers A n => gain (act p.2) p.1)
    (h0 : ∀ o g, 0 ≤ gain o g) (h1 : ∀ o g, gain o g ≤ 1) :
    ∃ o, ∫ p, gain (act p.2) p.1 ∂law π answer n ≤ ∫ g, gain o g ∂π + √(n * c / 2) := by
  refine AISafetyAtlas.InformationTheory.exists_blind_integral_ge (Q := blindLaw blind n) hm h0 h1 ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact klDiv_law_le hc n

/-- **How many noisy answers a rare success takes.** If every fixed output succeeds with probability
at most `q`, then success after `n` answers, times `log (1 / q)`, is at most `n * c + log 2`. -/
public theorem success_mul_log_le_of_rounds [MeasurableSpace.CountablyGenerated A] {O : Type*}
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ n g h, klDiv (answer n (g, h)) (blind n h) ≤ ENNReal.ofReal c) (n : ℕ)
    {good : O → G → Prop} {act : Answers A n → O}
    (hm : MeasurableSet {p : G × Answers A n | good (act p.2) p.1}) {q : ℝ} (hq : 0 < q)
    (hblind : ∀ o, π.real {g | good o g} ≤ q) :
    (law π answer n).real {p | good (act p.2) p.1} * Real.log (1 / q) ≤ n * c + Real.log 2 := by
  refine AISafetyAtlas.InformationTheory.success_mul_log_le (Q := blindLaw blind n) hm hq hblind
    (by positivity) ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact klDiv_law_le hc n

end Rounds

/-- A fair coin. -/
@[expose] public noncomputable def fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- A fair coin is a probability measure. -/
public instance : IsProbabilityMeasure fairCoin :=
  ⟨by simp [fairCoin, ENNReal.inv_two_add_inv_two]⟩

/-- **The price of a noisy yes-or-no answer.** An answer that is "yes" with probability `r` diverges
from a fair coin by `log 2 - h(r)`, with `h` the binary entropy: Shannon's capacity of a bit that is
wrong with probability `r`, or `1 - r`, in natural units. -/
public theorem klDiv_fairCoin (μ : Measure Bool) [IsProbabilityMeasure μ] :
    klDiv μ fairCoin = ENNReal.ofReal (Real.log 2 - Real.binEntropy (μ.real {true})) := by
  have hf : ∀ b : Bool, fairCoin {b} = 2⁻¹ := fun b => by cases b <;> simp [fairCoin]
  have hf' : ∀ b : Bool, fairCoin.real {b} = 2⁻¹ := fun b => by simp [Measure.real, hf]
  have hfalse : μ.real {false} = 1 - μ.real {true} := by
    rw [← probReal_compl_eq_one_sub (measurableSet_singleton true)]
    congr 1; ext b; cases b <;> simp
  have hl : ∀ x : ℝ, x * Real.log (x / 2⁻¹) = x * Real.log x + x * Real.log 2 := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [div_inv_eq_mul, Real.log_mul hx two_ne_zero, mul_add]
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton (fun b => by simp [hf])]
  congr 1
  simp only [Fintype.sum_bool, hf', hl, hfalse, probReal_univ, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog]
  ring

end AISafetyAtlas.Control.AdaptiveQuestions

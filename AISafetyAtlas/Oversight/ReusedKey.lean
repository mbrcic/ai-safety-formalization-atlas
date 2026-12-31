module

public import AISafetyAtlas.Control.AdaptiveQuestions
public import Mathlib.Probability.UniformOn
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import PaperLib.Compat.KullbackLeibler

/-!
# A secret used in many rounds, and what the feedback gives away

A detector may keep a secret, its key: which inputs it checks, or the seed of its random choices. If the key is drawn again for every round,
an attacker learns nothing about it from earlier rounds. If it is drawn once and used in `t` rounds, every round may tell the attacker
something about it: whether an attempt was caught, or any other feedback.

* `success_le_of_reused_key` -- **with at most `b` bits of feedback in each round, the attacker's chance to win grows by at most
  `√(t b log 2 / 2)`** over the best attack that knows nothing of the key. The feedback may depend on the key and on all earlier rounds,
  in any way, and the key may have any law.
* `success_le_pow_mul_of_reused_key` -- **in the same setting the chance to win is at most `2 ^ (t b) q`**, where `q` is the best chance
  of an attack that knows nothing of the key. Each sequence of messages has probability at most `1`, so the attacker does no better than
  one that tries all `2 ^ (t b)` of them. For rare wins, `q` below about `2 ^ (-t b)`, this is far below the additive bound.
* `klDiv_uniformOn_le` -- the step that counts bits: the law of a message with at most `M` values diverges from the uniform law on
  those values by at most `log M`.

So keeping one key for `t` rounds costs at most `√(t b log 2 / 2)` of the detector's chance to be right. Against the same attacker, a
key drawn anew in each round costs nothing (`AISafetyAtlas.Oversight.BackdoorDetection.le_integral_winProb`).

## Scope

The attacker's chance to win is any measurable function, with values in `[0, 1]`, of the key and of the attack, which the attacker
chooses from all the feedback. The bounds are upper bounds. For a key of four values and one bit a round, the multiplicative bound is
`2 ^ t / 4`; it is `1` after two rounds, and two truthful bits do let the attacker win always
(`AISafetyAtlas.Examples.Oversight.ReusedKey`).

## Provenance

The bound is `AISafetyAtlas.Control.AdaptiveQuestions.exists_blind_integral_ge_of_rounds`, with the uniform law on the messages as the
law that does not know the key. That `b` bits carry at most `b log 2` of information is standard. The multiplicative bound is the
counterpart, for rounds given by kernels, of `AISafetyAtlas.Control.AdaptiveQuestions.Protocol.posteriorValue_transcript_le`.
-/

open MeasureTheory InformationTheory ProbabilityTheory Finset

namespace AISafetyAtlas.Oversight.ReusedKey

open AISafetyAtlas.Control.AdaptiveQuestions

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- **What a message with at most `M` values can carry.** Any law of the message diverges from the uniform law on its values by at most
`log M`. -/
public theorem klDiv_uniformOn_le (μ : Measure A) [IsProbabilityMeasure μ] :
    klDiv μ (uniformOn Set.univ) ≤ ENNReal.ofReal (Real.log (Fintype.card A)) := by
  classical
  have hN : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hux : ∀ x : A, (uniformOn (Set.univ : Set A)).real {x} = 1 / Fintype.card A := fun x => by
    simp [Measure.real, uniformOn_univ]
  have hu : ∀ x : A, (uniformOn (Set.univ : Set A)) {x} ≠ 0 := fun x h => by
    have := hux x
    rw [Measure.real, h, ENNReal.toReal_zero] at this
    exact (one_div_pos.2 hN).ne this
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set A)) := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hu]
  refine ENNReal.ofReal_le_ofReal ?_
  have hterm (x : A) : μ.real {x} * Real.log (μ.real {x} / (uniformOn (Set.univ : Set A)).real {x}) =
      μ.real {x} * Real.log (μ.real {x}) + μ.real {x} * Real.log (Fintype.card A) := by
    rw [hux, div_div_eq_mul_div, div_one]
    rcases eq_or_ne (μ.real {x}) 0 with h | h
    · simp [h]
    · rw [Real.log_mul h hN.ne', mul_add]
  have hsum : ∑ x : A, μ.real {x} = 1 := by
    rw [sum_measureReal_singleton, coe_univ, probReal_univ]
  have hneg : ∑ x : A, μ.real {x} * Real.log (μ.real {x}) ≤ 0 :=
    sum_nonpos fun x _ => Real.mul_log_nonpos measureReal_nonneg measureReal_le_one
  rw [sum_congr rfl fun x _ => hterm x, sum_add_distrib, ← sum_mul, hsum, probReal_univ, probReal_univ]
  linarith

variable {G : Type*} [MeasurableSpace G]

/-- **A reused key gives away at most `√(t b log 2 / 2)`.** A key `g` is drawn once from `π` and used in `t` rounds. In each round the
attacker receives a message with at most `2 ^ b` values, whose law `feedback n (g, h)` may depend on the key and on the messages `h` of
the earlier rounds. Then it attacks with `attack h`, and wins with chance `win (attack h) g`. If no attack chosen without the messages
wins with chance above `q`, the attacker wins with chance at most `q + √(t b log 2 / 2)`. -/
public theorem success_le_of_reused_key {b : ℕ} (hA : Fintype.card A ≤ 2 ^ b) (π : Measure G) [IsProbabilityMeasure π]
    (feedback : ∀ n, Kernel (G × Answers A n) A) [∀ n, IsMarkovKernel (feedback n)] (t : ℕ) {O : Type*}
    {win : O → G → ℝ} {attack : Answers A t → O} (hm : Measurable fun p : G × Answers A t => win (attack p.2) p.1)
    (h0 : ∀ o g, 0 ≤ win o g) (h1 : ∀ o g, win o g ≤ 1) {q : ℝ} (hq : ∀ o, ∫ g, win o g ∂π ≤ q) :
    ∫ p, win (attack p.2) p.1 ∂law π feedback t ≤ q + √(t * b * Real.log 2 / 2) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set A)) := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hc : ∀ n g h, klDiv (feedback n (g, h)) (Kernel.const (Answers A n) (uniformOn Set.univ) h) ≤
      ENNReal.ofReal (b * Real.log 2) := fun n g h => by
    rw [Kernel.const_apply]
    refine (klDiv_uniformOn_le _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hA)
  obtain ⟨o, ho⟩ := exists_blind_integral_ge_of_rounds (π := π) hc t hm h0 h1
  have e : (t : ℝ) * (b * Real.log 2) = t * b * Real.log 2 := by ring
  rw [e] at ho
  linarith [hq o]

/-! ### A sharper bound for rare wins -/

/-- The answers of `n` rounds with finitely many values each take finitely many values. -/
public instance instFintypeAnswers : ∀ n, Fintype (Answers A n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => @instFintypeProd _ _ (instFintypeAnswers n) _

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- `n` rounds of answers with `card A` values each take `card A ^ n` values. -/
public theorem card_answers (n : ℕ) : Fintype.card (Answers A n) = Fintype.card A ^ n := by
  induction n with
  | zero => exact Fintype.card_punit
  | succ n ih =>
    rw [pow_succ, ← ih]
    exact Fintype.card_prod (Answers A n) A

omit [Nonempty A] in
/-- The law of key and messages puts on each sequence of messages at most the weight the key has: a probability is at most `1`. -/
private theorem lintegral_law_le (π : Measure G) [IsProbabilityMeasure π] (feedback : ∀ n, Kernel (G × Answers A n) A)
    [∀ n, IsMarkovKernel (feedback n)] (n : ℕ) {f : G × Answers A n → ENNReal} (hf : Measurable f) :
    ∫⁻ p, f p ∂law π feedback n ≤ ∫⁻ g, ∑ h, f (g, h) ∂π := by
  induction n with
  | zero =>
    have hφ : Measurable fun g : G => ((g, PUnit.unit) : G × Answers A 0) := measurable_id.prodMk measurable_const
    have e : law π feedback 0 = π.map fun g : G => ((g, PUnit.unit) : G × Answers A 0) := rfl
    rw [e, lintegral_map hf hφ]
    exact le_of_eq (lintegral_congr fun g => (Fintype.sum_unique (fun h : PUnit => f (g, h))).symm)
  | succ n ih =>
    have hφ : Measurable fun p : (G × Answers A n) × A => ((p.1.1, (p.1.2, p.2)) : G × Answers A (n + 1)) :=
      (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have e : law π feedback (n + 1) =
        (law π feedback n ⊗ₘ feedback n).map fun p : (G × Answers A n) × A => ((p.1.1, (p.1.2, p.2)) : G × Answers A (n + 1)) := rfl
    rw [e, lintegral_map hf hφ]
    refine le_trans (le_of_eq (Measure.lintegral_compProd (hf.comp hφ))) ?_
    have hstep : ∀ p : G × Answers A n, ∫⁻ a, f (p.1, (p.2, a)) ∂feedback n p ≤ ∑ a, f (p.1, (p.2, a)) := fun p => by
      rw [lintegral_fintype]
      exact Finset.sum_le_sum fun a _ => mul_le_of_le_one_right zero_le prob_le_one
    refine (lintegral_mono hstep).trans ((ih (Finset.measurable_sum _ fun a _ =>
      hf.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))).trans (le_of_eq ?_))
    refine lintegral_congr fun g => ?_
    exact (Fintype.sum_prod_type (fun h : Answers A n × A => f (g, h))).symm

/-- **A reused key multiplies a small chance to win by at most `2 ^ (t b)`.** In the setting of `success_le_of_reused_key`, if no attack
chosen without the messages wins with chance above `q`, the attacker wins with chance at most `2 ^ (t b) q`. For `q` below about
`2 ^ (-t b)` this is far below `q + √(t b log 2 / 2)`. -/
public theorem success_le_pow_mul_of_reused_key {b : ℕ} (hA : Fintype.card A ≤ 2 ^ b) (π : Measure G) [IsProbabilityMeasure π]
    (feedback : ∀ n, Kernel (G × Answers A n) A) [∀ n, IsMarkovKernel (feedback n)] (t : ℕ) {O : Type*}
    {win : O → G → ℝ} {attack : Answers A t → O} (hm : Measurable fun p : G × Answers A t => win (attack p.2) p.1)
    (h0 : ∀ o g, 0 ≤ win o g) (h1 : ∀ o g, win o g ≤ 1) {q : ℝ} (hq : ∀ o, ∫ g, win o g ∂π ≤ q) :
    ∫ p, win (attack p.2) p.1 ∂law π feedback t ≤ 2 ^ (t * b) * q := by
  have hmh : ∀ h : Answers A t, Measurable fun g => win (attack h) g := fun h =>
    hm.comp (measurable_id.prodMk measurable_const)
  have hint : ∀ h : Answers A t, Integrable (fun g => win (attack h) g) π := fun h =>
    Integrable.of_bound (hmh h).aestronglyMeasurable 1 (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 _ g)]
      exact h1 _ g)
  obtain ⟨h₀⟩ : Nonempty (Answers A t) := Fintype.card_pos_iff.1 (by rw [card_answers]; exact pow_pos Fintype.card_pos t)
  have hq0 : 0 ≤ q := (integral_nonneg fun g => h0 _ g).trans (hq (attack h₀))
  have hcard : (Fintype.card (Answers A t) : ℝ) ≤ 2 ^ (t * b) := by
    rw [card_answers, mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hA t
  have hlaw : Integrable (fun p : G × Answers A t => win (attack p.2) p.1) (law π feedback t) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 _ _)]
      exact h1 _ _)
  have key : ENNReal.ofReal (∫ p, win (attack p.2) p.1 ∂law π feedback t) ≤
      ENNReal.ofReal (Fintype.card (Answers A t) * q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hlaw (ae_of_all _ fun p => h0 _ _)]
    refine (lintegral_law_le π feedback t (ENNReal.measurable_ofReal.comp hm)).trans ?_
    simp only [Function.comp_apply]
    rw [lintegral_finsetSum _ fun h _ => (hmh h).ennreal_ofReal]
    calc ∑ h, ∫⁻ g, ENNReal.ofReal (win (attack h) g) ∂π = ∑ h : Answers A t, ENNReal.ofReal (∫ g, win (attack h) g ∂π) :=
          Finset.sum_congr rfl fun h _ => (ofReal_integral_eq_lintegral_ofReal (hint h) (ae_of_all _ fun g => h0 _ g)).symm
      _ ≤ ∑ _h : Answers A t, ENNReal.ofReal q := Finset.sum_le_sum fun h _ => ENNReal.ofReal_le_ofReal (hq _)
      _ = ENNReal.ofReal (Fintype.card (Answers A t) * q) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hq0)).1 key
  exact this.trans (mul_le_mul_of_nonneg_right hcard hq0)

end AISafetyAtlas.Oversight.ReusedKey

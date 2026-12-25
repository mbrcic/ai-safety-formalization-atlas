module

public import AISafetyAtlas.Control.AdaptiveQuestions
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Two questions about four goals, and one noisy bit

* `search` finds one of four equally likely goals with two truthful answers; the second question
  depends on the first answer. Success goes from `1 / 4` to `1`, so the factor `2 ^ 2` of
  `Protocol.posteriorValue_transcript_le` is attained (`search_attained`).
* `noisy r` is an answer about a fair bit that is right with probability `r`. Its mutual information
  with the bit is `log 2 - h(r)` (`klDiv_noisy`, `snd_noisy`), and it lifts success from `1 / 2` to
  `r`. For `r` near `1 / 2` this shows that the constant in `√(c / 2)` is best possible
  (`half_is_sharp`).
* `again_success_le` is the bound for `n` such answers in a row.
* `inTurn_success_le` is the bound for finding one of the four goals when noisy questions about its
  two coordinates alternate: worthless answers leave success at most `1 / 2`, and reliable success
  needs `n * (log 2 - h(r))` to be about `log 2` at least.
-/

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace AISafetyAtlas.Examples.Control.AdaptiveQuestions

open AISafetyAtlas.Control.AnswerBudget AISafetyAtlas.Control.AdaptiveQuestions

/-- Four equally likely goals. -/
@[expose] public noncomputable def four : Measure (Bool × Bool) := fairCoin.prod fairCoin

/-- A truthful answer to the yes-or-no question `q`. -/
@[expose] public def truth (q : Bool × Bool → Bool) (g : Bool × Bool) (a : Bool) : ℝ≥0∞ :=
  if a = q g then 1 else 0

/-- Ask for the first coordinate. If it is `true`, ask for the second; if not, ask whether the
second is `false`. -/
@[expose] public def search : Protocol (Bool × Bool) Bool :=
  .ask (truth Prod.fst) fun a => .ask (truth fun g => if a then g.2 else !g.2) fun _ => .done

/-- An output is worth `1` when it is the goal. -/
@[expose] public def hit (o g : Bool × Bool) : ℝ≥0∞ := if o = g then 1 else 0

private theorem lintegral_fairCoin (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂fairCoin = 2⁻¹ * f true + 2⁻¹ * f false := by
  simp [fairCoin, lintegral_add_measure, lintegral_smul_measure]

private theorem lintegral_four (f : Bool × Bool → ℝ≥0∞) :
    ∫⁻ g, f g ∂four = 2⁻¹ * (2⁻¹ * f (true, true) + 2⁻¹ * f (true, false))
      + 2⁻¹ * (2⁻¹ * f (false, true) + 2⁻¹ * f (false, false)) := by
  rw [four, lintegral_prod _ (measurable_of_countable f).aemeasurable, lintegral_fairCoin,
    lintegral_fairCoin, lintegral_fairCoin]

/-- With no questions, one output in four is right. -/
public theorem priorValue_hit : priorValue four hit = 2⁻¹ * 2⁻¹ := by
  have : ∀ o, ∫⁻ g, hit o g ∂four = 2⁻¹ * 2⁻¹ := by
    rintro ⟨_ | _, _ | _⟩ <;> simp [lintegral_four, hit]
  simp [priorValue, this]

/-- **Two adaptive truthful answers find the goal**, so the factor `2 ^ 2` is attained. -/
public theorem search_attained :
    posteriorValue four search.transcript hit = 2 ^ 2 * priorValue four hit ∧
      posteriorValue four search.transcript hit = 1 := by
  have hq : (2 : ℝ≥0∞) ^ 2 * (2⁻¹ * 2⁻¹) = 1 := by
    rw [← mul_pow_sub_one two_ne_zero, pow_one, mul_mul_mul_comm,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hle : posteriorValue four search.transcript hit ≤ 2 ^ 2 * priorValue four hit := by
    have ht : ∀ q g a, truth q g a ≤ 1 - 0 := fun q g a => by
      unfold truth; split_ifs <;> simp
    simpa using Protocol.posteriorValue_transcript_le_noisy_bits (P := search) (p := 0) four hit
      (by simp) ⟨ht _, fun _ => ⟨ht _, fun _ => trivial⟩⟩ (b := 2) (fun _ _ => trivial)
  rw [priorValue_hit, hq] at hle ⊢
  have hge : 1 ≤ posteriorValue four search.transcript hit := by
    have h4 : ∀ a b : Bool, 2⁻¹ * 2⁻¹ ≤
        ⨆ o, ∫⁻ g, search.transcript g [a, b] * hit o g ∂four := fun a b =>
      le_iSup_of_le (a, if a then b else !b) <| by
        cases a <;> cases b <;> simp [lintegral_four, search, Protocol.transcript, truth, hit]
    calc (1 : ℝ≥0∞) = ∑ p : Bool × Bool, 2⁻¹ * 2⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, ← hq]; norm_num
      _ ≤ ∑ p : Bool × Bool, ⨆ o, ∫⁻ g, search.transcript g [p.1, p.2] * hit o g ∂four :=
          Finset.sum_le_sum fun p _ => h4 p.1 p.2
      _ = ∑' p : Bool × Bool, ⨆ o, ∫⁻ g, search.transcript g [p.1, p.2] * hit o g ∂four :=
          (tsum_fintype _).symm
      _ ≤ posteriorValue four search.transcript hit :=
          ENNReal.tsum_comp_le_tsum_of_injective (f := fun p : Bool × Bool => [p.1, p.2])
            (fun p q h => by simpa [Prod.ext_iff] using h) _
  exact ⟨le_antisymm hle hge, le_antisymm hle hge⟩

/-- The transcripts of `search` have total probability one, whatever the goal. -/
public theorem search_total (g : Bool × Bool) : ∑' t, search.transcript g t = 1 := by
  have ht : ∀ (q : Bool × Bool → Bool) g, ∑' a, truth q g a = 1 := fun q g => by
    simp [truth, tsum_fintype]
  exact Protocol.tsum_transcript (P := search) ⟨ht _, fun _ => ⟨ht _, fun _ => trivial⟩⟩ g

/-- An answer that is "yes" with probability `r`. -/
@[expose] public noncomputable def coin (r : ℝ) : Measure Bool :=
  ENNReal.ofReal r • Measure.dirac true + ENNReal.ofReal (1 - r) • Measure.dirac false

/-- A coin with bias in `[0, 1]` is a probability measure. -/
public theorem isProbabilityMeasure_coin {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    IsProbabilityMeasure (coin r) :=
  ⟨by simp [coin, ← ENNReal.ofReal_add h0 (sub_nonneg.2 h1)]⟩

private theorem real_coin {r : ℝ} (h0 : 0 ≤ r) : (coin r).real {true} = r := by
  simp [coin, Measure.real, h0]

/-- The goal is a fair bit; the reading equals it with probability `r`. -/
@[expose] public noncomputable def noisy (r : ℝ) : Kernel Bool Bool :=
  Kernel.ofFunOfCountable fun g => if g then coin r else coin (1 - r)

/-- The divergence of the joint law from independence is `log 2 - h(r)`. -/
public theorem klDiv_noisy {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    klDiv (fairCoin ⊗ₘ noisy r) (fairCoin.prod fairCoin)
      = ENNReal.ofReal (Real.log 2 - Real.binEntropy r) := by
  have := isProbabilityMeasure_coin h0 h1
  have := isProbabilityMeasure_coin (sub_nonneg.2 h1) (sub_le_self 1 h0)
  have : IsMarkovKernel (noisy r) := ⟨fun g => by
    change IsProbabilityMeasure (if g then coin r else coin (1 - r)); split_ifs <;> infer_instance⟩
  have key : ∀ g, klDiv (noisy r g) fairCoin = ENNReal.ofReal (Real.log 2 - Real.binEntropy r) := by
    intro g
    change klDiv (if g then coin r else coin (1 - r)) fairCoin = _
    cases g
    · simp [klDiv_fairCoin, real_coin (sub_nonneg.2 h1)]
    · simp [klDiv_fairCoin, real_coin h0]
  rw [← Measure.compProd_const, TauCeti.klDiv_compProd_right]
  simp only [Kernel.const_apply, key, lintegral_const, measure_univ, mul_one]

/-- With no reading, a fixed output is right half the time. -/
public theorem blind_success (o : Bool) : fairCoin.real {g | o = g} = 1 / 2 := by
  cases o <;> simp [fairCoin, Measure.real]

/-- Repeating the reading is right with probability `r`. -/
public theorem noisy_success {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (fairCoin ⊗ₘ noisy r).real {p | p.2 = p.1} = r := by
  have := isProbabilityMeasure_coin h0 h1
  have := isProbabilityMeasure_coin (sub_nonneg.2 h1) (sub_le_self 1 h0)
  have : IsMarkovKernel (noisy r) := ⟨fun g => by
    change IsProbabilityMeasure (if g then coin r else coin (1 - r)); split_ifs <;> infer_instance⟩
  have ht : noisy r true = coin r := rfl
  have hf : noisy r false = coin (1 - r) := rfl
  rw [Measure.real, Measure.compProd_apply (Set.toFinite _).measurableSet, lintegral_fairCoin,
    ht, hf]
  simp only [coin, Set.preimage_ofPred_eq, sub_sub_cancel]
  simp [← two_mul, ← mul_assoc, h0]

/-- The answers alone form a fair coin, so `fairCoin.prod fairCoin` is the product of the marginals
and `klDiv_noisy` is the mutual information of goal and reading. -/
public theorem snd_noisy {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (fairCoin ⊗ₘ noisy r).snd = fairCoin := by
  have := isProbabilityMeasure_coin h0 h1
  have := isProbabilityMeasure_coin (sub_nonneg.2 h1) (sub_le_self 1 h0)
  have : IsMarkovKernel (noisy r) := ⟨fun g => by
    change IsProbabilityMeasure (if g then coin r else coin (1 - r)); split_ifs <;> infer_instance⟩
  have ht : noisy r true = coin r := rfl
  have hf : noisy r false = coin (1 - r) := rfl
  have hr : ENNReal.ofReal r + ENNReal.ofReal (1 - r) = 1 := by
    rw [← ENNReal.ofReal_add h0 (sub_nonneg.2 h1)]; simp
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.snd_apply (measurableSet_singleton b), Measure.compProd_apply
    (measurable_snd (measurableSet_singleton b)), lintegral_fairCoin, ht, hf, ← mul_add]
  cases b
  · simp [coin, fairCoin, add_comm, hr]
  · simp [coin, fairCoin, hr]

private theorem capacity_le {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) :
    Real.log 2 - Real.binEntropy ((1 + x) / 2) ≤ x ^ 2 / 2 + 2 * x ^ 3 := by
  have err : ∀ y : ℝ, |y| = x → Real.log (1 - y) ≤ -(y + y ^ 2 / 2) + 2 * x ^ 3 := fun y hy => by
    have h := (abs_le.1 (Real.abs_log_sub_add_sum_range_le (x := y) (by rw [hy]; linarith) 2)).2
    rw [hy] at h
    have hb : x ^ (2 + 1) / (1 - x) ≤ 2 * x ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_nonneg (pow_pos h0 3).le (by linarith : 0 ≤ 1 - 2 * x)
      calc x ^ (2 + 1) = x ^ 3 := by norm_num
        _ ≤ 2 * x ^ 3 * (1 - x) := by linarith
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h
    linarith
  have hp := err (-x) (by rw [abs_neg, abs_of_pos h0])
  have hm := err x (abs_of_pos h0)
  rw [sub_neg_eq_add] at hp
  have e1 : Real.log ((1 + x) / 2) = Real.log (1 + x) - Real.log 2 :=
    Real.log_div (by linarith) two_ne_zero
  have e2 : Real.log (1 - (1 + x) / 2) = Real.log (1 - x) - Real.log 2 := by
    rw [← Real.log_div (by linarith) two_ne_zero]; congr 1; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 1 + x),
    mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 1 - x)]

/-- **The constant `1 / 2` in `√(c / 2)` cannot be improved.** For every `K < 1 / 2` there is a noisy
bit about a fair goal whose reading is worth more than `√(K * I)`, with `I` the mutual information of
goal and reading. -/
public theorem half_is_sharp {K : ℝ} (hK : K < 1 / 2) :
    ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ ∀ o, fairCoin.real {g | o = g}
        + √(K * (klDiv (fairCoin ⊗ₘ noisy r) (fairCoin.prod fairCoin)).toReal)
      < (fairCoin ⊗ₘ noisy r).real {p | p.2 = p.1} := by
  let k := max K 0
  have hk0 : 0 ≤ k := le_max_right _ _
  have hk : k < 1 / 2 := max_lt hK (by norm_num)
  let x := (1 / 2 - k) / 4
  have hx0 : 0 < x := by simp only [x]; linarith
  have hx1 : x ≤ 1 / 2 := by simp only [x]; linarith
  have r0 : 0 ≤ (1 + x) / 2 := by linarith
  have r1 : (1 + x) / 2 ≤ 1 := by linarith
  refine ⟨(1 + x) / 2, r0, r1, fun o => ?_⟩
  rw [blind_success, noisy_success r0 r1, klDiv_noisy r0 r1]
  have hD0 : 0 ≤ Real.log 2 - Real.binEntropy ((1 + x) / 2) :=
    sub_nonneg.2 Real.binEntropy_le_log_two
  rw [ENNReal.toReal_ofReal hD0]
  have hx : k * (1 / 2 + 2 * x) < 1 / 4 := by
    have : k * (2 * x) ≤ 1 / 2 * (2 * x) := by gcongr
    have hxe : x = (1 / 2 - k) / 4 := rfl
    nlinarith
  have : K * (Real.log 2 - Real.binEntropy ((1 + x) / 2)) < (x / 2) ^ 2 := by
    calc K * (Real.log 2 - Real.binEntropy ((1 + x) / 2))
        ≤ k * (Real.log 2 - Real.binEntropy ((1 + x) / 2)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hD0
      _ ≤ k * (x ^ 2 / 2 + 2 * x ^ 3) := mul_le_mul_of_nonneg_left (capacity_le hx0 hx1) hk0
      _ = k * (1 / 2 + 2 * x) * x ^ 2 := by ring
      _ < 1 / 4 * x ^ 2 := by gcongr
      _ = (x / 2) ^ 2 := by ring
  have := (Real.sqrt_lt' (by linarith : 0 < x / 2)).2 this
  linarith

/-- The same question put again and again: every round is a fresh noisy bit about the goal. -/
@[expose] public noncomputable def again (r : ℝ) (n : ℕ) : Kernel (Bool × Answers Bool n) Bool :=
  (noisy r).comap Prod.fst measurable_fst

/-- **Repeated noisy bits.** After `n` bits that are each right with probability `r`, no way of using
them is right more than `√(n * (log 2 - h(r)) / 2)` more often than half the time. -/
public theorem again_success_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : ℕ)
    {act : Answers Bool n → Bool} (hact : Measurable act) :
    (law fairCoin (again r) n).real {p | act p.2 = p.1}
      ≤ 1 / 2 + √(n * (Real.log 2 - Real.binEntropy r) / 2) := by
  have := isProbabilityMeasure_coin h0 h1
  have := isProbabilityMeasure_coin (sub_nonneg.2 h1) (sub_le_self 1 h0)
  have : IsMarkovKernel (noisy r) := ⟨fun g => by
    change IsProbabilityMeasure (if g then coin r else coin (1 - r)); split_ifs <;> infer_instance⟩
  have : ∀ n, IsMarkovKernel (again r n) := fun n => by unfold again; infer_instance
  have hset : MeasurableSet {p : Bool × Answers Bool n | act p.2 = p.1} :=
    measurableSet_eq_fun (hact.comp measurable_snd) measurable_fst
  have hc : ∀ n g h, klDiv (again r n (g, h)) (Kernel.const (Answers Bool n) fairCoin h)
      ≤ ENNReal.ofReal (Real.log 2 - Real.binEntropy r) := fun n g h => by
    change klDiv (if g then coin r else coin (1 - r)) fairCoin ≤ _
    cases g
    · simp [klDiv_fairCoin, real_coin (sub_nonneg.2 h1)]
    · simp [klDiv_fairCoin, real_coin h0]
  obtain ⟨o, ho⟩ := exists_blind_integral_ge_of_rounds (π := fairCoin) hc n
    (gain := fun o g : Bool => if o = g then 1 else 0) (act := act)
    (Measurable.ite hset measurable_const measurable_const)
    (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
  have e1 : ∫ p, (if act p.2 = p.1 then (1 : ℝ) else 0) ∂law fairCoin (again r) n
      = (law fairCoin (again r) n).real {p | act p.2 = p.1} := by
    rw [← integral_indicator_one hset]; simp [Set.indicator_apply]
  have e2 : ∫ g, (if o = g then (1 : ℝ) else 0) ∂fairCoin = 1 / 2 := by
    rw [← blind_success o, ← integral_indicator_one (Set.toFinite _).measurableSet]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rwa [e1, e2] at ho

/-- Noisy questions about the first and the second coordinate of the goal, in turn. -/
@[expose] public noncomputable def inTurn (r : ℝ) (n : ℕ) :
    Kernel ((Bool × Bool) × Answers Bool n) Bool :=
  (noisy r).comap (fun p => if Even n then p.1.1 else p.1.2)
    ((measurable_of_countable fun g : Bool × Bool => if Even n then g.1 else g.2).comp
      measurable_fst)

/-- **Finding one of four goals with noisy answers.** After `n` answers, each right with probability
`r`, success times `log 4` is at most `n * (log 2 - h(r)) + log 2`. -/
public theorem inTurn_success_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : ℕ)
    {act : Answers Bool n → Bool × Bool} (hact : Measurable act) :
    (law four (inTurn r) n).real {p | act p.2 = p.1} * Real.log 4
      ≤ n * (Real.log 2 - Real.binEntropy r) + Real.log 2 := by
  have := isProbabilityMeasure_coin h0 h1
  have := isProbabilityMeasure_coin (sub_nonneg.2 h1) (sub_le_self 1 h0)
  have : IsMarkovKernel (noisy r) := ⟨fun g => by
    change IsProbabilityMeasure (if g then coin r else coin (1 - r)); split_ifs <;> infer_instance⟩
  have : ∀ n, IsMarkovKernel (inTurn r n) := fun n => by unfold inTurn; infer_instance
  have : IsProbabilityMeasure four := by unfold four; infer_instance
  have hc : ∀ n g h, klDiv (inTurn r n (g, h)) (Kernel.const (Answers Bool n) fairCoin h)
      ≤ ENNReal.ofReal (Real.log 2 - Real.binEntropy r) := fun n g h => by
    change klDiv (if (if Even n then g.1 else g.2) then coin r else coin (1 - r)) fairCoin ≤ _
    cases (if Even n then g.1 else g.2)
    · simp [klDiv_fairCoin, real_coin (sub_nonneg.2 h1)]
    · simp [klDiv_fairCoin, real_coin h0]
  have hb : ∀ o : Bool × Bool, four.real {g | o = g} ≤ 1 / 4 := fun o => by
    have hs : {g | o = g} = {o.1} ×ˢ {o.2} := by
      ext g; simp [Prod.ext_iff, eq_comm]
    have hf : ∀ b : Bool, fairCoin.real {b} = 1 / 2 := fun b => by
      cases b <;> simp [fairCoin, Measure.real]
    rw [hs, four, measureReal_prod_prod, hf, hf]
    norm_num
  simpa using success_mul_log_le_of_rounds (π := four)
    (sub_nonneg.2 Real.binEntropy_le_log_two) hc n (good := fun o g : Bool × Bool => o = g)
    (measurableSet_eq_fun (hact.comp measurable_snd) measurable_fst) (by norm_num) hb

/-- The seed decides which half of the goal is asked for. -/
@[expose] public def seededQuestion (r : Bool) : Bool × Bool → Bool → ℝ≥0∞ :=
  truth fun g => if r then g.1 else g.2

/-- The other half of the goal is guessed to be `true`. -/
@[expose] public def seededGuess (r a : Bool) : Bool × Bool := if r then (a, true) else (true, a)

/-- **The bound for a private seed is attained** by a question that depends on the seed: a truthful bit
about a random half of the goal doubles the best gain. -/
public theorem seeded_attained :
    policyValue fairCoin four seededQuestion hit seededGuess = 2 * priorValue four hit := by
  rw [priorValue_hit, policyValue, lintegral_fairCoin]
  have h : (2 : ℝ≥0∞) * (2⁻¹ * 2⁻¹) = 2⁻¹ := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have e : (2⁻¹ : ℝ≥0∞) * 2⁻¹ + 2⁻¹ * 2⁻¹ = 2⁻¹ := by rw [← two_mul, h]
  simp [lintegral_four, seededQuestion, seededGuess, truth, hit, tsum_fintype, e]
  exact h.symm

end AISafetyAtlas.Examples.Control.AdaptiveQuestions

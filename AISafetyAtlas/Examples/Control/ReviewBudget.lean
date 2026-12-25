module

public import AISafetyAtlas.Control.ReviewBudget
public import AISafetyAtlas.Examples.Control.AdaptiveQuestions
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Buying noisy answers about one bit

The goal is a fair bit, and each answer equals it with probability `r`, so it carries
`log 2 - h(r)`.

* `eighth_is_sharp` -- the `1 / 8` in `c / (8 * k)` cannot be lowered: one weak answer at the right
  price does better than any smaller constant allows.
* `half_is_sharp` -- nor can the `1 / 2` in `c / (2 * k ^ 2)`: for every smaller constant there is an
  answer that is worth its price although the constant says one answer is already too many.
* `retry` asks once, and a second time only if the first answer is "no". It buys `3 / 2` answers on
  average (`expectedAsked_retry`), and `retry_net_le` is the bound after paying for them.
  `retry_not_worth` gives prices at which it does not pay.
* `find_one_of_four` -- finding one of four equally likely goals with probability `s` takes at least
  `(2 * s - 1) * log 2 / c` answers on average, for every way of asking and of stopping.
-/

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace AISafetyAtlas.Examples.Control.ReviewBudget

open AISafetyAtlas.Control.AdaptiveQuestions AISafetyAtlas.Control.ReviewBudget
open AISafetyAtlas.Examples.Control.AdaptiveQuestions

private theorem lintegral_fairCoin (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂fairCoin = 2⁻¹ * f true + 2⁻¹ * f false := by
  simp [fairCoin, lintegral_add_measure, lintegral_smul_measure]

private theorem isMarkovKernel_noisy {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    IsMarkovKernel (noisy r) := ⟨fun g => by
  have := isProbabilityMeasure_coin h0 h1
  have := isProbabilityMeasure_coin (sub_nonneg.2 h1) (sub_le_self 1 h0)
  change IsProbabilityMeasure (if g then coin r else coin (1 - r)); split_ifs <;> infer_instance⟩

/-- The law of the goal and the first answer, for a first answer that is a noisy copy of the goal. -/
private theorem law_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    {answer : ∀ n, Kernel (Bool × Answers Bool n) Bool} (ha : answer 0 = again r 0)
    (s : Set (Bool × Bool)) :
    (law fairCoin answer 1).real {p | (p.1, p.2.2) ∈ s} = (fairCoin ⊗ₘ noisy r).real s := by
  have := isMarkovKernel_noisy h0 h1
  have hm : Measurable fun p : (Bool × Answers Bool 0) × Bool => (p.1.1, (p.1.2, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hs : MeasurableSet {p : Bool × Answers Bool 1 | (p.1, p.2.2) ∈ s} :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) (Set.toFinite s).measurableSet
  have hg : Measurable fun g : Bool => (g, (PUnit.unit : Answers Bool 0)) :=
    measurable_id.prodMk measurable_const
  have : IsMarkovKernel (again r 0) := by unfold again; infer_instance
  have h0' : law fairCoin answer 0 = fairCoin.map fun g => (g, (PUnit.unit : Answers Bool 0)) := rfl
  have : IsProbabilityMeasure (law fairCoin answer 0) :=
    h0' ▸ Measure.isProbabilityMeasure_map hg.aemeasurable
  refine congrArg ENNReal.toReal ?_
  change ((law fairCoin answer 0 ⊗ₘ answer 0).map fun p => (p.1.1, (p.1.2, p.2))) _ = _
  rw [ha, Measure.map_apply hm hs, Measure.compProd_apply (hm hs),
    Measure.compProd_apply (Set.toFinite s).measurableSet]
  exact lintegral_map (Kernel.measurable_kernel_prodMk_left (hm hs)) hg

/-- One noisy answer, repeated as the output, is right with probability `r`. -/
public theorem again_one_success {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (law fairCoin (again r) 1).real {p | p.2.2 = p.1} = r :=
  (law_one h0 h1 rfl {p | p.2 = p.1}).trans (noisy_success h0 h1)

/-- **The `1 / 8` cannot be lowered.** For every `K < 1 / 8` there are a noisy answer and a price `k`
at which buying one answer beats every fixed output by more than `K * c / k`, after paying. -/
public theorem eighth_is_sharp {K : ℝ} (hK : K < 1 / 8) :
    ∃ r k : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 0 < k ∧ ∀ o,
      fairCoin.real {g | o = g} + K * (Real.log 2 - Real.binEntropy r) / k
        < (law fairCoin (again r) 1).real {p | p.2.2 = p.1}
          - k * expectedAsked fairCoin (again r) (fun _ => Set.univ) 1 := by
  obtain ⟨r, h0, h1, h⟩ := AdaptiveQuestions.half_is_sharp (K := 4 * max K 0)
    (by have := max_lt hK (by norm_num : (0 : ℝ) < 1 / 8); linarith)
  have hc0 : 0 ≤ Real.log 2 - Real.binEntropy r := sub_nonneg.2 Real.binEntropy_le_log_two
  have := isMarkovKernel_noisy h0 h1
  have : ∀ n, IsMarkovKernel (again r n) := fun n => by unfold again; infer_instance
  have h := h true
  rw [blind_success, noisy_success h0 h1, klDiv_noisy h0 h1, ENNReal.toReal_ofReal hc0] at h
  have hD : 0 < r - 1 / 2 := by
    linarith [Real.sqrt_nonneg (4 * max K 0 * (Real.log 2 - Real.binEntropy r))]
  refine ⟨r, (r - 1 / 2) / 2, h0, h1, by linarith, fun o => ?_⟩
  rw [blind_success, again_one_success h0 h1, expectedAsked_univ]
  have hlt := (Real.sqrt_lt' hD).1 (by linarith :
    √(4 * max K 0 * (Real.log 2 - Real.binEntropy r)) < r - 1 / 2)
  have hle : K * (Real.log 2 - Real.binEntropy r) ≤ max K 0 * (Real.log 2 - Real.binEntropy r) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hc0
  have : K * (Real.log 2 - Real.binEntropy r) / ((r - 1 / 2) / 2) < (r - 1 / 2) / 2 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  push_cast
  linarith

/-- **The `1 / 2` in the number of answers cannot be lowered.** For every `K < 1 / 2` there are a
noisy answer and a price `k` with `K * c / k ^ 2 ≤ 1`, at which one answer is worth its price. -/
public theorem half_is_sharp {K : ℝ} (hK : K < 1 / 2) :
    ∃ r k : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 0 < k ∧
      K * (Real.log 2 - Real.binEntropy r) / k ^ 2
        ≤ expectedAsked fairCoin (again r) (fun _ => Set.univ) 1 ∧
      ∀ o, fairCoin.real {g | o = g}
        < (law fairCoin (again r) 1).real {p | p.2.2 = p.1}
          - k * expectedAsked fairCoin (again r) (fun _ => Set.univ) 1 := by
  obtain ⟨r, h0, h1, h⟩ := AdaptiveQuestions.half_is_sharp hK
  have hc0 : 0 ≤ Real.log 2 - Real.binEntropy r := sub_nonneg.2 Real.binEntropy_le_log_two
  have := isMarkovKernel_noisy h0 h1
  have : ∀ n, IsMarkovKernel (again r n) := fun n => by unfold again; infer_instance
  have hE : expectedAsked fairCoin (again r) (fun _ => Set.univ) 1 = 1 := by
    simpa using expectedAsked_univ (π := fairCoin) (answer := again r) 1
  have h := h true
  rw [blind_success, noisy_success h0 h1, klDiv_noisy h0 h1, ENNReal.toReal_ofReal hc0] at h
  set x := √(K * (Real.log 2 - Real.binEntropy r)) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hkx : x ≤ max x ((r - 1 / 2) / 2) := le_max_left _ _
  have hk0 : 0 < max x ((r - 1 / 2) / 2) := lt_max_of_lt_right (by linarith)
  refine ⟨r, max x ((r - 1 / 2) / 2), h0, h1, hk0, ?_, fun o => ?_⟩
  · rw [hE, div_le_iff₀ (by positivity)]
    have : K * (Real.log 2 - Real.binEntropy r) ≤ x ^ 2 := by
      rcases le_total 0 (K * (Real.log 2 - Real.binEntropy r)) with hs | hs
      · rw [hx, Real.sq_sqrt hs]
      · exact hs.trans (sq_nonneg x)
    nlinarith
  · rw [blind_success, again_one_success h0 h1, hE]
    have : max x ((r - 1 / 2) / 2) < r - 1 / 2 := max_lt (by linarith) (by linarith)
    linarith

/-- The histories after which a question is asked: at the start, and once more after a "no". -/
@[expose] public def askAfterNo : ∀ n, Set (Answers Bool n)
  | 0 => Set.univ
  | 1 => {h | h.2 = false}
  | _ + 2 => ∅

/-- Ask for the bit, and ask again if the answer is "no". Rounds without a question are fair coins. -/
@[expose] public noncomputable def retry (r : ℝ) : ∀ n, Kernel (Bool × Answers Bool n) Bool
  | 0 => again r 0
  | 1 => Kernel.piecewise (s := {p : Bool × Answers Bool 1 | p.2.2 = false})
      ((measurable_snd.comp measurable_snd) (measurableSet_singleton false)) (again r 1)
      (Kernel.const _ fairCoin)
  | _ + 2 => Kernel.const _ fairCoin

private theorem retry_one (r : ℝ) (p : Bool × Answers Bool 1) :
    retry r 1 p = if p.2.2 = false then noisy r p.1 else fairCoin :=
  Kernel.piecewise_apply (s := {p : Bool × Answers Bool 1 | p.2.2 = false})
    (hs := (measurable_snd.comp measurable_snd) (measurableSet_singleton false))
    (κ := again r 1) (η := Kernel.const _ fairCoin) p

private theorem isMarkovKernel_retry {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : ℕ) :
    IsMarkovKernel (retry r n) := by
  have := isMarkovKernel_noisy h0 h1
  have : ∀ n, IsMarkovKernel (again r n) := fun n => by unfold again; infer_instance
  match n with
  | 0 => exact this 0
  | 1 => exact ⟨fun p => by rw [retry_one]; split_ifs <;> infer_instance⟩
  | _ + 2 => exact inferInstanceAs (IsMarkovKernel (Kernel.const _ fairCoin))

/-- Asking again only after a "no" buys one answer and a half on average. -/
public theorem expectedAsked_retry {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    expectedAsked fairCoin (retry r) askAfterNo 2 = 3 / 2 := by
  have := isMarkovKernel_noisy h0 h1
  have := isMarkovKernel_retry h0 h1
  have e0 : (law fairCoin (retry r) 0).real {p | p.2 ∈ askAfterNo 0} = 1 := by
    exact (congrArg _ (Set.eq_univ_of_forall fun _ => trivial)).trans probReal_univ
  have e1 : (law fairCoin (retry r) 1).real {p | p.2 ∈ askAfterNo 1} = 1 / 2 := by
    refine (law_one h0 h1 rfl (Prod.snd ⁻¹' {false})).trans ?_
    rw [Measure.real, ← Measure.snd_apply (measurableSet_singleton false), snd_noisy h0 h1]
    simp [fairCoin]
  rw [expectedAsked, Finset.sum_range_succ, Finset.sum_range_one, e0, e1]
  norm_num

private theorem measurableSet_askAfterNo : ∀ n, MeasurableSet (askAfterNo n)
  | 0 => .univ
  | 1 => measurable_snd (measurableSet_singleton false)
  | _ + 2 => .empty

/-- A question that is asked carries `log 2 - h(r)`, and a round without one carries nothing. -/
private theorem retry_carries {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (∀ n g, ∀ h ∈ askAfterNo n,
        klDiv (retry r n (g, h)) (Kernel.const (Answers Bool n) fairCoin h)
          ≤ ENNReal.ofReal (Real.log 2 - Real.binEntropy r)) ∧
      ∀ n g, ∀ h ∉ askAfterNo n,
        retry r n (g, h) = Kernel.const (Answers Bool n) fairCoin h := by
  have := isProbabilityMeasure_coin h0 h1
  have := isProbabilityMeasure_coin (sub_nonneg.2 h1) (sub_le_self 1 h0)
  have hbit : ∀ g : Bool, klDiv (noisy r g) fairCoin
      ≤ ENNReal.ofReal (Real.log 2 - Real.binEntropy r) := fun g => by
    have hr : ∀ {q : ℝ}, 0 ≤ q → (coin q).real {true} = q := fun hq => by
      simp [coin, Measure.real, hq]
    change klDiv (if g then coin r else coin (1 - r)) fairCoin ≤ _
    cases g
    · simp [klDiv_fairCoin, hr (sub_nonneg.2 h1)]
    · simp [klDiv_fairCoin, hr h0]
  have hc : ∀ n g, ∀ h ∈ askAfterNo n,
      klDiv (retry r n (g, h)) (Kernel.const (Answers Bool n) fairCoin h)
        ≤ ENNReal.ofReal (Real.log 2 - Real.binEntropy r)
    | 0, g, h, _ => hbit g
    | 1, g, h, hh => ((retry_one r (g, h)).trans (if_pos hh)) ▸ hbit g
    | _ + 2, _, _, hh => hh.elim
  have hn : ∀ n g, ∀ h ∉ askAfterNo n,
      retry r n (g, h) = Kernel.const (Answers Bool n) fairCoin h
    | 0, _, _, hh => (hh trivial).elim
    | 1, _, _, hh => (retry_one r _).trans (if_neg hh)
    | _ + 2, _, _, _ => rfl
  exact ⟨hc, hn⟩

/-- Success as an average gain, with and without the answers. -/
private theorem retry_gain (r : ℝ) {act : Answers Bool 2 → Bool} (hact : Measurable act) (o : Bool) :
    (Measurable fun p : Bool × Answers Bool 2 => if act p.2 = p.1 then (1 : ℝ) else 0) ∧
      ∫ p, (if act p.2 = p.1 then (1 : ℝ) else 0) ∂law fairCoin (retry r) 2
        = (law fairCoin (retry r) 2).real {p | act p.2 = p.1} ∧
      ∫ g, (if o = g then (1 : ℝ) else 0) ∂fairCoin = 1 / 2 := by
  have hset : MeasurableSet {p : Bool × Answers Bool 2 | act p.2 = p.1} :=
    measurableSet_eq_fun (hact.comp measurable_snd) measurable_fst
  refine ⟨Measurable.ite hset measurable_const measurable_const, ?_, ?_⟩
  · rw [← integral_indicator_one hset]; simp [Set.indicator_apply]
  · rw [← blind_success o, ← integral_indicator_one (Set.toFinite _).measurableSet]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

/-- **Asking again only when in doubt.** At price `k` per answer, no use of the answers beats a coin
flip by more than `(log 2 - h(r)) / (8 * k)` after paying for the `3 / 2` answers it takes on
average. -/
public theorem retry_net_le {r k : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hk : 0 < k)
    {act : Answers Bool 2 → Bool} (hact : Measurable act) :
    (law fairCoin (retry r) 2).real {p | act p.2 = p.1} - k * (3 / 2)
      ≤ 1 / 2 + (Real.log 2 - Real.binEntropy r) / (8 * k) := by
  have := isMarkovKernel_retry h0 h1
  obtain ⟨o, ho⟩ := exists_blind_net_gain_le (π := fairCoin) measurableSet_askAfterNo
    (sub_nonneg.2 Real.binEntropy_le_log_two) hk (retry_carries h0 h1).1 (retry_carries h0 h1).2 2
    (gain := fun o g : Bool => if o = g then 1 else 0) (act := act) (retry_gain r hact true).1
    (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
  rwa [(retry_gain r hact o).2.1, (retry_gain r hact o).2.2, expectedAsked_retry h0 h1] at ho

/-- **When asking again does not pay.** If the price `k` satisfies `(log 2 - h(r)) / (2 * k ^ 2) ≤
3 / 2`, a coin flip with no questions does at least as well, after paying. -/
public theorem retry_not_worth {r k : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hk : 0 < k)
    (hdear : (Real.log 2 - Real.binEntropy r) / (2 * k ^ 2) ≤ 3 / 2)
    {act : Answers Bool 2 → Bool} (hact : Measurable act) :
    (law fairCoin (retry r) 2).real {p | act p.2 = p.1} - k * (3 / 2) ≤ 1 / 2 := by
  have := isMarkovKernel_retry h0 h1
  rw [← expectedAsked_retry h0 h1] at hdear
  obtain ⟨o, ho⟩ := exists_blind_net_gain_nonpos (π := fairCoin) measurableSet_askAfterNo
    (sub_nonneg.2 Real.binEntropy_le_log_two) hk (retry_carries h0 h1).1 (retry_carries h0 h1).2
    hdear (gain := fun o g : Bool => if o = g then 1 else 0) (act := act) (retry_gain r hact true).1
    (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
  rwa [(retry_gain r hact o).2.1, (retry_gain r hact o).2.2, expectedAsked_retry h0 h1] at ho

/-- **One of four goals.** With answers that carry at most `c` each, being right with probability `s`
takes `m` answers on average with `(2 * s - 1) * log 2 ≤ m * c`, and `m` is at most the number of
rounds. -/
public theorem find_one_of_four {answer : ∀ n, Kernel ((Bool × Bool) × Answers Bool n) Bool}
    {blind : ∀ n, Kernel (Answers Bool n) Bool} [∀ n, IsMarkovKernel (answer n)]
    [∀ n, IsMarkovKernel (blind n)] {S : ∀ n, Set (Answers Bool n)} (hS : ∀ n, MeasurableSet (S n))
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ n g, ∀ h ∈ S n, klDiv (answer n (g, h)) (blind n h) ≤ ENNReal.ofReal c)
    (hn : ∀ n g, ∀ h ∉ S n, answer n (g, h) = blind n h) (n : ℕ)
    {act : Answers Bool n → Bool × Bool} (hact : Measurable act) :
    (2 * (law four answer n).real {p | act p.2 = p.1} - 1) * Real.log 2
        ≤ expectedAsked four answer S n * c ∧ expectedAsked four answer S n ≤ n := by
  have : IsProbabilityMeasure four := by unfold four; infer_instance
  refine ⟨?_, expectedAsked_le n⟩
  have hb : ∀ o : Bool × Bool, four.real {g | o = g} ≤ 1 / 4 := fun o => by
    have hs : {g | o = g} = {o.1} ×ˢ {o.2} := by
      ext g; simp [Prod.ext_iff, eq_comm]
    have hf : ∀ b : Bool, fairCoin.real {b} = 1 / 2 := fun b => by
      cases b <;> simp [fairCoin, Measure.real]
    rw [hs, four, measureReal_prod_prod, hf, hf]
    norm_num
  have h := success_mul_log_le_of_asked (π := four) hS hc0 hc hn n
    (good := fun o g : Bool × Bool => o = g)
    (measurableSet_eq_fun (hact.comp measurable_snd) measurable_fst) (by norm_num) hb
  have h4 : Real.log (1 / (1 / 4)) = 2 * Real.log 2 := by
    rw [show (1 : ℝ) / (1 / 4) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h4] at h
  linarith

end AISafetyAtlas.Examples.Control.ReviewBudget

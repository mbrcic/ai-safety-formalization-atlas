module

public import AISafetyAtlas.InformationTheory.MutualInfoKL
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import PaperLib.Compat.KullbackLeibler

/-!
# How much a reading can be worth, in terms of the information it carries

Someone acts for a goal they do not know, after a reading that depends on it. The gain is a number
in `[0, 1]`. Compare the real law of goal and reading with a law in which the reading is drawn
without regard to the goal, and let `c` bound the divergence of the first from the second.

* `exists_blind_integral_ge` -- some fixed output, chosen without the reading, does at most
  `√(c / 2)` worse than the best use of the reading.
* `exists_policy_integral_ge` -- the same on top of a context that is seen anyway: some policy that
  uses only the context does at most `√(c / 2)` worse than any policy that also uses the reading.
* `exists_guess_le_add_sqrt_condMutualInfoKL` -- for a monitor that reports a label `Y` from what it
  sees, `X`, reading a further text `Z` adds at most `√(I(Y; Z | X) / 2)` to its accuracy.
* `success_mul_log_le` -- if no fixed output succeeds with probability above `q`, then success `s`
  with the reading satisfies `s * log (1 / q) ≤ c + log 2`.

All rest on two facts about any two probability measures: `integral_le_integral_add_sqrt` for a
function with values in `[0, 1]`, and `measureReal_mul_log_le` for an event. The first is strong for
small `c`, the second when blind success is rare.

The constant `1 / 2` is best possible: `half_is_sharp` in the example module
`AISafetyAtlas.Examples.Control.AdaptiveQuestions`.

## Scope

Goals and readings form arbitrary measurable spaces and outputs are an arbitrary type; the context is
countable, and in the monitor form so are the labels and texts. The reference law of the reading is
any probability measure. With the true marginal, or the true law given the context, the divergence is
the mutual information; another reference gives a larger number that is often easier to compute.
Logarithms are natural. These are upper bounds: a reading that carries much may be worth nothing, and
nothing is said about finding a good monitor.

## Provenance

A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of learning
algorithms*, NeurIPS 2017, Lemma 1: `|E f(X, Y) - E f(X̄, Ȳ)| ≤ √(2 σ² I(X; Y))` for a
`σ`-subgaussian `f`, with `X̄, Ȳ` independent copies. A function with values in `[0, 1]` is
`1/2`-subgaussian, which gives `√(I / 2)`. `integral_le_integral_add_sqrt` is that case, for any two
laws; it is Pinsker's inequality for functions. The event form is the step behind Fano's inequality.

U. Anwar et al., *Analyzing and Improving Chain-of-Thought Monitorability Through Information
Theory*, arXiv:2602.18297, Proposition 2.7, is the monitor form with `√(2 * I(Y; Z | X))`, twice the
bound here, for finite alphabets. A Lean proof of the printed
bound is vendored under `vendor/FormalPapers`.

Pinsker's inequality for events and the variational bound are from Tau Ceti, through
`vendor/FormalPapers`.
-/
open MeasureTheory InformationTheory ProbabilityTheory Set

namespace AISafetyAtlas.InformationTheory

open scoped ENNReal

/-- A measurable function with values in `[0, 1]` is integrable under a finite measure. -/
private theorem integrable_of_unit {β : Type*} [MeasurableSpace β] {m : Measure β}
    [IsFiniteMeasure m] {f : β → ℝ} (hf : Measurable f) (h0 : ∀ b, 0 ≤ f b) (h1 : ∀ b, f b ≤ 1) :
    Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (.of_forall fun b => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h0 b, h1 b])

section TwoLaws

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

/-- **Pinsker's inequality for functions with values in `[0, 1]`.** The expectations under two laws
differ by at most the square root of half the divergence. -/
public theorem two_mul_sq_integral_sub_le_klDiv {f : α → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ENNReal.ofReal (2 * (∫ x, f x ∂μ - ∫ x, f x ∂ν) ^ 2) ≤ klDiv μ ν := by
  let ρ : Measure ℝ := volume.restrict (Icc 0 1)
  have hρ : IsProbabilityMeasure ρ := ⟨by simp [ρ]⟩
  let s : Set (α × ℝ) := {p | p.2 < f p.1}
  have hs : MeasurableSet s := measurableSet_lt measurable_snd (hf.comp measurable_fst)
  have key : ∀ (m : Measure α) [IsProbabilityMeasure m], (m.prod ρ).real s = ∫ x, f x ∂m := by
    intro m _
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hf.aestronglyMeasurable, Measure.real,
      Measure.prod_apply hs]
    congr 1
    refine lintegral_congr fun x => ?_
    have : Prod.mk x ⁻¹' s ∩ Icc 0 1 = Ico 0 (f x) := by
      ext t
      simp only [s, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Icc, mem_Ico]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans (h1 x)⟩⟩
    rw [Measure.restrict_apply (measurable_prodMk_left hs), this, Real.volume_Ico, sub_zero]
  have h := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ.prod ρ) (ν := ν.prod ρ) hs
  rw [key μ, key ν] at h
  rwa [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left] at h

/-- If the divergence of `μ` from `ν` is at most `c`, a function with values in `[0, 1]` has
expectation under `μ` at most `√(c / 2)` above its expectation under `ν`. -/
public theorem integral_le_integral_add_sqrt {f : α → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) {c : ℝ} (hc : klDiv μ ν ≤ ENNReal.ofReal c) :
    ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν + √(c / 2) := by
  have h := (two_mul_sq_integral_sub_le_klDiv (μ := μ) (ν := ν) hf h0 h1).trans hc
  rcases le_or_gt c 0 with hc0 | hc0
  · rw [ENNReal.ofReal_of_nonpos hc0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
    have hd : ∫ x, f x ∂μ - ∫ x, f x ∂ν = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    linarith [Real.sqrt_nonneg (c / 2)]
  · have hsq := (ENNReal.ofReal_le_ofReal_iff hc0.le).1 h
    linarith [Real.le_sqrt_of_sq_le (show (∫ x, f x ∂μ - ∫ x, f x ∂ν) ^ 2 ≤ c / 2 by linarith)]

/-- **An event that is rare under `ν` can only be likely under `μ` at a price in divergence.** -/
public theorem measureReal_mul_log_le {s : Set α} (hs : MeasurableSet s) {q c : ℝ} (hq : 0 < q)
    (hνs : ν.real s ≤ q) (hc0 : 0 ≤ c) (hc : klDiv μ ν ≤ ENNReal.ofReal c) :
    μ.real s * Real.log (1 / q) ≤ c + Real.log 2 := by
  let f : α → ℝ := s.indicator fun _ => Real.log (1 / q)
  have hexp : (fun x => Real.exp (f x)) = fun x => s.indicator (fun _ => 1 / q - 1) x + 1 := by
    ext x
    by_cases hx : x ∈ s
    · simp [f, hx, Real.exp_neg, Real.exp_log hq]
    · simp [f, hx]
  have hint : Integrable (s.indicator fun _ => 1 / q - 1) ν := (integrable_const _).indicator hs
  have h := (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := μ) (ν := ν) (f := f)
    ((integrable_const _).indicator hs) (by rw [hexp]; exact hint.add (integrable_const 1))).trans hc
  rw [ENNReal.ofReal_le_ofReal_iff hc0, hexp, integral_add hint (integrable_const 1),
    integral_indicator_const _ hs, integral_indicator_const _ hs] at h
  have hZ : ν.real s * (1 / q - 1) + 1 ≤ 2 := by
    have : ν.real s * (1 / q) ≤ 1 := by rw [mul_one_div]; exact div_le_one_of_le₀ hνs hq.le
    linarith [measureReal_nonneg (μ := ν) (s := s)]
  have hZ0 : 0 < ν.real s * (1 / q - 1) + 1 := by
    have h1 : 0 ≤ ν.real s * (1 / q) := by positivity
    have h2 := measureReal_le_one (μ := ν) (s := s)
    by_cases hs1 : ν.real s = 1
    · rw [hs1]; simp [hq]
    · linarith [lt_of_le_of_ne h2 hs1]
  have := Real.log_le_log hZ0 hZ
  simp only [smul_eq_mul, integral_const, probReal_univ, mul_one] at h
  linarith

end TwoLaws

section Blind

variable {G A O : Type*} [MeasurableSpace G] [MeasurableSpace A]

/-- The best use of a reading beats some fixed output by at most `√(c / 2)`, where `c` bounds the
divergence of the joint law of goal and reading from independence. `gain o g` is what output `o` is
worth under goal `g`. -/
public theorem exists_blind_integral_ge {γ : Measure (G × A)} [IsProbabilityMeasure γ]
    {π : Measure G} [IsProbabilityMeasure π] {Q : Measure A} [IsProbabilityMeasure Q]
    {gain : O → G → ℝ} {act : A → O} (hm : Measurable fun p : G × A => gain (act p.2) p.1)
    (h0 : ∀ o g, 0 ≤ gain o g) (h1 : ∀ o g, gain o g ≤ 1) {c : ℝ}
    (hc : klDiv γ (π.prod Q) ≤ ENNReal.ofReal c) :
    ∃ o, ∫ p, gain (act p.2) p.1 ∂γ ≤ ∫ g, gain o g ∂π + √(c / 2) := by
  have h := integral_le_integral_add_sqrt hm (fun _ => h0 _ _) (fun _ => h1 _ _) hc
  have hint : Integrable (fun p : G × A => gain (act p.2) p.1) (π.prod Q) :=
    integrable_of_unit hm (fun _ => h0 _ _) (fun _ => h1 _ _)
  rw [integral_prod_symm _ hint] at h
  obtain ⟨a, ha⟩ := exists_integral_le hint.integral_prod_right
  exact ⟨act a, h.trans (by gcongr)⟩

/-- **When blind success is rare, success has a price in divergence.** `good` is the set of pairs of
output and goal that count as a success. If every fixed output succeeds with probability at most
`q`, then success with the reading, times `log (1 / q)`, is at most the divergence plus `log 2`. -/
public theorem success_mul_log_le {γ : Measure (G × A)} [IsProbabilityMeasure γ]
    {π : Measure G} [IsProbabilityMeasure π] {Q : Measure A} [IsProbabilityMeasure Q]
    {good : O → G → Prop} {act : A → O} (hm : MeasurableSet {p : G × A | good (act p.2) p.1})
    {q c : ℝ} (hq : 0 < q) (hblind : ∀ o, π.real {g | good o g} ≤ q) (hc0 : 0 ≤ c)
    (hc : klDiv γ (π.prod Q) ≤ ENNReal.ofReal c) :
    γ.real {p | good (act p.2) p.1} * Real.log (1 / q) ≤ c + Real.log 2 := by
  refine measureReal_mul_log_le hm hq ?_ hc0 hc
  refine ENNReal.toReal_le_of_le_ofReal hq.le ?_
  rw [Measure.prod_apply_symm hm]
  calc ∫⁻ a, π ((fun g => (g, a)) ⁻¹' {p | good (act p.2) p.1}) ∂Q
      ≤ ∫⁻ _a, ENNReal.ofReal q ∂Q := lintegral_mono fun a =>
        (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq.le).2 (hblind (act a))
    _ = ENNReal.ofReal q := by simp

end Blind

section Context

variable {G X A O : Type*} [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace A]

/-- **The value of an extra reading, on top of what is already seen.** `ρ` is the law of goal and
context, and `κ x` is any law for the reading given the context alone. Whatever a policy does with
context and reading, some policy that sees only the context does at most `√(c / 2)` worse, where `c`
bounds the divergence of the real law from the one in which the reading is drawn from `κ`. -/
public theorem exists_policy_integral_ge [Countable X] [MeasurableSingletonClass X]
    {ρ : Measure (G × X)} [IsProbabilityMeasure ρ] {κ : Kernel X A} [IsMarkovKernel κ]
    {γ : Measure ((G × X) × A)} [IsProbabilityMeasure γ] {gain : O → G → X → ℝ} {act : X → A → O}
    (hm : Measurable fun p : (G × X) × A => gain (act p.1.2 p.2) p.1.1 p.1.2)
    (h0 : ∀ o g x, 0 ≤ gain o g x) (h1 : ∀ o g x, gain o g x ≤ 1) {c : ℝ}
    (hc : klDiv γ (ρ ⊗ₘ Kernel.prodMkLeft G κ) ≤ ENNReal.ofReal c) :
    ∃ blind : X → O, ∫ p, gain (act p.1.2 p.2) p.1.1 p.1.2 ∂γ
      ≤ ∫ p, gain (blind p.2) p.1 p.2 ∂ρ + √(c / 2) := by
  have h := integral_le_integral_add_sqrt hm (fun _ => h0 _ _ _) (fun _ => h1 _ _ _) hc
  let s : X → Set (G × X) := fun x => Prod.snd ⁻¹' {x}
  have hs : ∀ x, MeasurableSet (s x) := fun x => measurable_snd (measurableSet_singleton x)
  have hdis : Pairwise (Function.onFun Disjoint s) := fun x y hxy =>
    (disjoint_singleton.2 hxy).preimage _
  have hcov : ⋃ x, s x = univ := by ext p; simp [s]
  -- the best single reading for each context
  have hsec : ∀ x, Measurable fun p : (G × X) × A => gain (act x p.2) p.1.1 x := fun x =>
    hm.comp (((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd)
  have hbest : ∀ x, ∃ a, ∫ p in s x, ∫ b, gain (act x b) p.1 x ∂κ x ∂ρ
      ≤ ∫ p in s x, gain (act x a) p.1 x ∂ρ := fun x => by
    have hint : Integrable (fun p : (G × X) × A => gain (act x p.2) p.1.1 x)
        ((ρ.restrict (s x)).prod (κ x)) := integrable_of_unit (hsec x) (fun _ => h0 _ _ _) (fun _ => h1 _ _ _)
    obtain ⟨a, ha⟩ := exists_integral_le hint.integral_prod_right
    refine ⟨a, le_trans (le_of_eq ?_) ha⟩
    exact integral_integral_swap hint
  choose best hbest using hbest
  refine ⟨fun x => act x (best x), h.trans ?_⟩
  gcongr
  have hF : Measurable fun p : G × X => ∫ b, gain (act p.2 b) p.1 p.2 ∂κ p.2 :=
    (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := Kernel.prodMkLeft G κ)).measurable
  have hB : Measurable fun p : G × X => gain (act p.2 (best p.2)) p.1 p.2 :=
    hm.comp (measurable_id.prodMk ((measurable_of_countable best).comp measurable_snd))
  rw [Measure.integral_compProd (integrable_of_unit hm (fun _ => h0 _ _ _) (fun _ => h1 _ _ _))]
  have split : ∀ {f : G × X → ℝ}, Integrable f ρ →
      HasSum (fun x => ∫ p in s x, f p ∂ρ) (∫ p, f p ∂ρ) := fun {f} hf => by
    have := hasSum_integral_iUnion (f := f) (μ := ρ) hs hdis hf.integrableOn
    rwa [hcov, setIntegral_univ] at this
  refine hasSum_le (fun x => ?_)
    (split (integrable_of_unit hF (fun p => integral_nonneg fun _ => h0 _ _ _) fun p => ?_))
    (split (integrable_of_unit hB (fun _ => h0 _ _ _) (fun _ => h1 _ _ _)))
  · refine le_trans (le_of_eq ?_) ((hbest x).trans (le_of_eq ?_))
    · exact setIntegral_congr_fun (hs x) fun p hp => by
        obtain rfl : p.2 = x := hp
        rfl
    · exact setIntegral_congr_fun (hs x) fun p hp => by
        obtain rfl : p.2 = x := hp
        rfl
  · have hsl : Measurable fun b => gain (act p.2 b) p.1 p.2 := hm.comp measurable_prodMk_left
    calc ∫ b, gain (act p.2 b) p.1 p.2 ∂κ p.2 ≤ ∫ _b, (1 : ℝ) ∂κ p.2 :=
          integral_mono (integrable_of_unit hsl (fun _ => h0 _ _ _) (fun _ => h1 _ _ _)) (integrable_const 1)
            fun _ => h1 _ _ _
      _ = 1 := by simp

end Context

section Monitor

variable {Ω S T U : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSpace U] [Countable S] [Countable T] [Countable U] [MeasurableSingletonClass S]
  [MeasurableSingletonClass T] [MeasurableSingletonClass U]

/-- **What reading the reasoning can add to a monitor.** `Y` is what the monitor should report, `X`
what it always sees, `Z` the extra text. Whatever rule guesses `Y` from `X` and `Z`, some rule that
sees only `X` is right at most `√(I(Y; Z | X) / 2)` less often. -/
public theorem exists_guess_le_add_sqrt_condMutualInfoKL {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → S} {Z : Ω → T} {X : Ω → U} (hY : Measurable Y) (hZ : Measurable Z) (hX : Measurable X)
    (hfin : condMutualInfoKL Y Z X μ ≠ ∞) (guess : U → T → S) :
    ∃ blind : U → S, μ.real {ω | guess (X ω) (Z ω) = Y ω}
      ≤ μ.real {ω | blind (X ω) = Y ω} + √((condMutualInfoKL Y Z X μ).toReal / 2) := by
  classical
  have := isMarkovKernel_condLaw (Z := X) (μ := μ) hZ
  have hγ : IsProbabilityMeasure (μ.map fun ω => ((Y ω, X ω), Z ω)) :=
    Measure.isProbabilityMeasure_map ((hY.prodMk hX).prodMk hZ).aemeasurable
  have hρ : IsProbabilityMeasure (μ.map fun ω => (Y ω, X ω)) :=
    Measure.isProbabilityMeasure_map (hY.prodMk hX).aemeasurable
  obtain ⟨blind, hb⟩ := exists_policy_integral_ge (κ := condLaw X Z μ)
    (ρ := μ.map fun ω => (Y ω, X ω)) (γ := μ.map fun ω => ((Y ω, X ω), Z ω))
    (gain := fun o g _ => if o = g then 1 else 0) (act := guess) (measurable_of_countable _)
    (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)
    (ENNReal.ofReal_toReal hfin).ge
  refine ⟨blind, ?_⟩
  rw [integral_map ((hY.prodMk hX).prodMk hZ).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable,
    integral_map (hY.prodMk hX).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable] at hb
  have acc : ∀ W : Ω → S, Measurable W →
      ∫ ω, (if W ω = Y ω then (1 : ℝ) else 0) ∂μ = μ.real {ω | W ω = Y ω} := fun W hW => by
    have hset : MeasurableSet {ω | W ω = Y ω} := by
      have := (measurableSet_eq_fun (f := fun p : S × S => p.1) (g := fun p => p.2)
        measurable_fst measurable_snd).preimage (hW.prodMk hY)
      exact this
    rw [← integral_indicator_one hset]
    rfl
  have h1 := acc (fun ω => guess (X ω) (Z ω))
    ((measurable_of_countable fun p : U × T => guess p.1 p.2).comp (hX.prodMk hZ))
  have h2 := acc (fun ω => blind (X ω)) ((measurable_of_countable blind).comp hX)
  rw [← h1, ← h2]
  exact hb

end Monitor

end AISafetyAtlas.InformationTheory

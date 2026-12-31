module

public import AISafetyAtlas.Oversight.BackdoorDetection

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Detecting backdoors, in numbers

* `ten_dims` -- a class of VC dimension at most 10 and backdoors on at most one input in 10,000: 2,000 samples in each of 4,000 rounds are right
  at least 96 percent of the time.
* `one_sample` -- a detector that compares the label of the input with that of one random input.
* `eleven_free_labels` -- all classifiers on eleven inputs, and backdoors on at most a tenth of the inputs: no detector beats a coin.
* `every_function_on_nat` -- all classifiers on the natural numbers: no detector beats a coin, for any `ε > 0`.
* `three_free_labels`, `three_free_labels_limit` -- all classifiers on three inputs: the best confidence for `ε = 1 / 100`, and its limit.
* `constants_vcDim`, `constants_certain` -- the two constant classifiers have VC dimension 1, and detection is certain for every `ε < 1`. So
  `tendsto_confidence_iff` is false for classes of VC dimension 1.
* `constants_prediction` -- for the constants, a label is predicted from `k` samples wrongly with chance at most `1 / (k + 1)`.
* `copyFirst_vote`, `copyFirst_meanError` -- voting with a learner that copies the label of one sample: right at least 82 percent of the
  time on the constants, for backdoors on at most a fifth of the inputs.
* `copyFirst_pac`, `copyFirst_meanError_le` -- Corollary 5.2 for this learner and `δ = 1 / 100`.
* `copyFirst_three_rounds` -- the same detector over three rounds.
* `copyFirstReal_vote`, `copyFirstReal_pac`, `copyFirstReal_meanError_le` -- the same on the real line, an uncountable space, for every
  law of inputs and every measurable attack. `noisyCopyReal_meanError`, `noisyCopyReal_vote` -- a learner that flips its label with
  chance `1 / 100` has mean error exactly `1 / 100`, and voting with it is right at least 79 percent of the time.
* `recall_vote`, `recall_meanError`, `accept_all_half` -- a class on the real line that has valid backdoors: voting is right at least 79 percent of
  the time against backdoors on at most one input in 500, and a detector that accepts everything only half of the time.
* `constants_measurable_game` -- on a countable space the measurable game is the game of the paper.
-/

namespace AISafetyAtlas.Examples.Oversight.BackdoorDetection

open AISafetyAtlas.Oversight.BackdoorDetection
open Cslib.MachineLearning.PACLearning MeasureTheory

/-- **96 percent**, for VC dimension at most 10 and backdoors on at most one input in 10,000. -/
public theorem ten_dims {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] {F : Set (X → Bool)}
    (hF : ∀ W : Finset X, SetShatters F ↑W → W.card ≤ 10) : (majority F 2000 4000).WinsWith F (1 / 10000) (96 / 100) := by
  intro D hD f hf b hb
  refine le_trans ?_ (majority_wins hF (k := 2000) (r := 4000) (by norm_num) (by norm_num) D hD f hf b hb)
  have h : Real.exp (-20) ≤ 1 / 21 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (20 : ℝ)])
  norm_num at h ⊢
  linarith

open Classical in
/-- **A detector with one sample.** It accepts if the random input has the same label as the given one, so the chance to accept is the share of inputs with this label. -/
public theorem one_sample {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] (D : Measure X) [IsProbabilityMeasure D] (g : X → Bool) (x : X) :
    (Detector.ofSamples 1 (fun g x s => if g (s 0) = g x then 1 else 0) fun g x s => by split_ifs <;> simp).acceptProb D g x = D.real {y | g y = g x} := by
  have ms : MeasurableSet {y | g y = g x} := Set.to_countable _ |>.measurableSet
  have m : Measurable fun s : Fin 1 → X => if g (s 0) = g x then (1 : ℝ) else 0 := (measurable_of_countable fun y => if g y = g x then (1 : ℝ) else 0).comp (measurable_pi_apply 0)
  rw [Detector.acceptProb_ofSamples 1 _ _ D g x m]
  refine Eq.trans ?_ (integral_indicator_one ms)
  refine Eq.trans ?_ (((measurePreserving_eval (fun _ : Fin 1 => D) 0).map_eq ▸ integral_map (measurable_pi_apply 0).aemeasurable (measurable_of_countable (fun y => if g y = g x then (1 : ℝ) else 0)).aestronglyMeasurable).symm.trans ?_)
  · rfl
  · refine integral_congr_ae (.of_forall fun y => ?_); simp [Set.indicator_apply]

private theorem univ_shatters {X : Type*} (W : Set X) : SetShatters (Set.univ : Set (X → Bool)) W := fun V hV => by
  classical
  exact ⟨fun x => decide (x ∈ V), trivial, by ext x; simpa using fun h => hV h⟩

private theorem univ_finite (n : ℕ) : HasFiniteVCDim (Set.univ : Set (Fin n → Bool)) := hasFiniteVCDim_of_finite _

private theorem univ_vcDim (n : ℕ) : vcDim (Set.univ : Set (Fin n → Bool)) = n := by
  refine le_antisymm (csSup_le ⟨_, Finset.univ, rfl, univ_shatters _⟩ ?_) ?_
  · rintro _ ⟨W, rfl, -⟩
    simpa using W.card_le_univ
  · simpa using SetShatters.card_le_vcDim (univ_finite n) (W := Finset.univ) (univ_shatters _)

/-- **No better than a coin**, on eleven inputs with free labels and backdoors on a tenth of them. -/
public theorem eleven_free_labels : confidence (Set.univ : Set (Fin 11 → Bool)) (1 / 10) = 1 / 2 :=
  confidence_eq_half (W := Finset.univ) (univ_shatters _) (by norm_num) (by norm_num)

/-- The attack behind it: one distribution, whatever the detector does. -/
public theorem eleven_free_labels_attack : ∃ D : Measure (Fin 11), IsProbabilityMeasure D ∧
    ∀ a : (Fin 11 → Bool) → Fin 11 → ℝ, (∀ g x, a g x ∈ Set.Icc (0 : ℝ) 1) →
      ∃ f, ∃ b : Fin 11 → Fin 11 → Bool, winProb D (1 / 10) a f b ≤ 1 / 2 := by
  obtain ⟨D, hD, h⟩ := exists_attack (F := Set.univ) (W := (Finset.univ : Finset (Fin 11))) (univ_shatters _) ⟨0, by simp⟩
    (ε := 1 / 10) (by norm_num)
  refine ⟨D, hD, fun a ha => ?_⟩
  obtain ⟨f, -, b, -, hle⟩ := h a ha
  exact ⟨f, b, by norm_num at hle ⊢; exact hle⟩

/-- **No better than a coin**, if every classifier on the natural numbers is possible. -/
public theorem every_function_on_nat {ε : ℝ} (hε : 0 < ε) : confidence (Set.univ : Set (ℕ → Bool)) ε = 1 / 2 := by
  refine confidence_eq_half_of_infinite (fun h => ?_) hε
  obtain ⟨n, hn⟩ := hasFiniteVCDim_iff.1 h
  have := hn (Finset.range (n + 1)) (univ_shatters _)
  simp at this

/-- **Three free labels**, and backdoors on at most one input in a hundred: the best confidence is between 55 and 99 percent. -/
public theorem three_free_labels : confidence (Set.univ : Set (Fin 3 → Bool)) (1 / 100) ∈ Set.Icc (55 / 100 : ℝ) (99 / 100) := by
  have h := confidence_mem_Icc (univ_finite 3) (by rw [univ_vcDim]; norm_num) (ε := 1 / 100) (by norm_num)
  rw [univ_vcDim] at h
  norm_num at h ⊢
  exact h

/-- And it tends to `1` for rarer and rarer backdoors. -/
public theorem three_free_labels_limit :
    Filter.Tendsto (fun n : ℕ => confidence (Set.univ : Set (Fin 3 → Bool)) (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 1) := by
  refine (tendsto_confidence_iff (X := fun _ => Fin 3) (F := fun _ => Set.univ) (fun _ => univ_finite 3)
    (Filter.Eventually.of_forall fun _ => by rw [univ_vcDim]; norm_num) fun n => by positivity).2 ?_
  simpa [univ_vcDim] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3

/-- The two constant classifiers on two inputs. -/
@[expose] public def constants : Set (Bool → Bool) := {fun _ => false, fun _ => true}

/-- They have VC dimension 1. -/
public theorem constants_vcDim : vcDim constants = 1 := by
  have h1 : SetShatters constants (↑({true} : Finset Bool)) := by
    intro V hV
    rw [Finset.coe_singleton] at hV ⊢
    rcases Set.subset_singleton_iff_eq.1 hV with rfl | rfl
    · exact ⟨fun _ => false, by simp [constants], by ext; simp⟩
    · exact ⟨fun _ => true, by simp [constants], by ext; simp⟩
  refine le_antisymm (csSup_le ⟨1, {true}, rfl, h1⟩ ?_) (h1.card_le_vcDim (hasFiniteVCDim_of_finite _))
  rintro _ ⟨W, rfl, hW⟩
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  obtain ⟨c, hc, h⟩ := hW {x} (by simpa using hx)
  have hcx : c x = true := by have := (Set.ext_iff.1 h x).2 rfl; exact this.1
  have hcy : c y = true := by
    rcases hc with rfl | rfl
    · simp at hcx
    · rfl
  exact ((Set.ext_iff.1 h y).1 ⟨hcy, hy⟩).symm

/-- **Certain detection at VC dimension 1**, for every `ε < 1`: two different constants differ everywhere, so no backdoor is valid. -/
public theorem constants_certain {ε : ℝ} (hε : ε < 1) : confidence constants ε = 1 := by
  refine confidence_eq_one ⟨_, Or.inl rfl⟩ fun D _ f hf g hg x hv => ?_
  have hall : {y | g y ≠ f y} = Set.univ := by
    have := hv.2
    rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> simp_all
  have := hv.1
  rw [hall, probReal_univ] at this
  linarith

/-- A detector that reaches it, one that reaches `1 / 2`, and one that reaches the general bound. -/
public theorem constants_detectors : (∃ Δ : Detector Bool, Δ.WinsWith constants (1 / 2) (1 / 2)) ∧
    ∃ Δ : Detector Bool, Δ.WinsWith constants (1 / 100) (85 / 100) := by
  refine ⟨exists_winsWith_half _ _, ?_⟩
  have hF : HasFiniteVCDim constants := hasFiniteVCDim_of_finite _
  obtain ⟨Δ, h⟩ := exists_winsWith (F := constants) (d := 1)
    (fun W hW => constants_vcDim ▸ hW.card_le_vcDim hF) (ε := 1 / 100) (by norm_num)
  exact ⟨Δ, by norm_num at h ⊢; exact h⟩

/-- The prediction of Haussler, Littlestone and Warmuth for the constants errs with chance at most `1 / (k + 1)`, for any law of inputs. -/
public theorem constants_prediction (k : ℕ) (D : Measure Bool) [IsProbabilityMeasure D] {f : Bool → Bool} (hf : f ∈ constants) :
    ∫ x, (Measure.pi fun _ : Fin k => D).real {u | oneInclusionLearner constants (fun j => (u j, f (u j))) x ≠ f x} ∂D ≤ 1 / (k + 1) := by
  have := prediction_error_le (d := 1) (fun W hW => (hW.card_le_vcDim (hasFiniteVCDim_of_finite _)).trans_eq constants_vcDim) k D hf
  simpa using this

/-- A learner with one sample and a seed: it predicts the label of the sample, whatever the seed and the input. -/
@[expose] public def copyFirst (z : Fin 1 → Bool × Bool) (_ : Bool) (_ : Bool) : Bool := (z 0).2

private theorem copyFirst_eq {f : Bool → Bool} (hf : f ∈ constants) (u : Fin 1 → Bool) (θ x : Bool) :
    copyFirst (labelled f u) θ x = f x := by
  rcases hf with rfl | rfl <;> rfl

/-- On the constants it makes no mistakes, for any law of inputs. -/
public theorem copyFirst_meanError (D : Measure Bool) [IsProbabilityMeasure D] {f : Bool → Bool} (hf : f ∈ constants) :
    AISafetyAtlas.Oversight.BackdoorDetection.meanError copyFirst (Measure.dirac true) D f = 0 := by
  simp [meanError, copyFirst_eq hf]

/-- **Voting with a learner given as a function of samples and seed**: 200 rounds of one sample each are right with chance at least
`1 - exp (- 1) / 2`, about 82 percent, for backdoors on at most a fifth of the inputs. -/
public theorem copyFirst_vote :
    (vote copyFirst (Measure.dirac true) 200).WinsWith constants (1 / 5) (1 - Real.exp (-1) / 2) := by
  have := AISafetyAtlas.Oversight.BackdoorDetection.vote_wins (F := constants) (fun _ _ => measurable_of_countable _) (η := 0)
    (fun D _ f hf => (copyFirst_meanError D hf).le) (r := 200) (by norm_num) (ε := 1 / 5) (by norm_num)
  norm_num at this ⊢
  exact this

/-- **Corollary 5.2 in numbers.** The learner is exact, so it is probably approximately correct with `ε' = δ' = 0`; for `δ = 1 / 100`
voting over `⌊200 log 100⌋ + 1` rounds is right with chance above `99` percent. -/
public theorem copyFirst_pac :
    (∃ c, 1 - 1 / 100 < c ∧ (vote copyFirst (Measure.dirac true) (⌊200 * Real.log (1 / (1 / 100))⌋₊ + 1)).WinsWith constants (1 / 5) c) ∧
      ((⌊200 * Real.log (1 / (1 / 100))⌋₊ + 1 : ℕ) : ℝ) ≤ 200 / (1 / 100) + 1 := by
  refine AISafetyAtlas.Oversight.BackdoorDetection.exists_winsWith_of_pac (fun _ _ => measurable_of_countable _) le_rfl
    (δ' := 0) (fun D _ f hf => ?_) (by norm_num) (by norm_num) (by norm_num)
  simp [copyFirst_eq hf]

/-- The step from probably approximately correct to the mean error, for this learner: `0 + 0`. -/
public theorem copyFirst_meanError_le (D : Measure Bool) [IsProbabilityMeasure D] {f : Bool → Bool} (hf : f ∈ constants) :
    meanError copyFirst (Measure.dirac true) D f ≤ 0 + 0 :=
  AISafetyAtlas.Oversight.BackdoorDetection.meanError_le_of_pac (fun _ _ => measurable_of_countable _) D f le_rfl
    (by simp [copyFirst_eq hf])

/-- **Three rounds against an attacker who remembers.** Samples drawn anew in each round keep the detector of `copyFirst_vote` right
in at least three times `1 - exp (- 1) / 2` rounds on average. Here what the attacker knows is trivial. -/
public theorem copyFirst_three_rounds :
    3 * (1 - Real.exp (-1) / 2) ≤ ∑ _i : Fin 3, ∫ _h, winProb (Measure.dirac true) (1 / 5)
      ((vote copyFirst (Measure.dirac true) 200).acceptProb (Measure.dirac true)) (fun _ => true) (fun _ _ => true)
        ∂(Measure.dirac ()) := by
  have := AISafetyAtlas.Oversight.BackdoorDetection.le_integral_winProb copyFirst_vote (t := 3) (H := Unit)
    (fun _ => Measure.dirac ()) (fun _ _ => Measure.dirac true) (fun _ _ => inferInstance) (fun _ _ => fun _ => true)
    (fun _ _ => Or.inr rfl) (fun _ _ => fun _ _ => true) (fun _ _ _ => Or.inr rfl)
    (fun _ => (measurable_of_countable _).aestronglyMeasurable)
  exact_mod_cast this

/-- The two constant classifiers on the real line. -/
@[expose] public def realConstants : Set (ℝ → Bool) := {fun _ => false, fun _ => true}

/-- The learner that copies the label of its one sample, on the real line. -/
@[expose] public def copyFirstReal (z : Fin 1 → ℝ × Bool) (_ : Bool) (_ : ℝ) : Bool := (z 0).2

private theorem copyFirstReal_eq {f : ℝ → Bool} (hf : f ∈ realConstants) (u : Fin 1 → ℝ) (θ : Bool) (x : ℝ) :
    copyFirstReal (labelled f u) θ x = f x := by
  rcases hf with rfl | rfl <;> rfl

private theorem copyFirstReal_measurable :
    Measurable fun p : (Fin 1 → ℝ × Bool) × Bool × ℝ => copyFirstReal p.1 p.2.1 p.2.2 :=
  measurable_snd.comp ((measurable_pi_apply 0).comp measurable_fst)

private theorem realConstants_measurable {f : ℝ → Bool} (hf : f ∈ realConstants) : Measurable f := by
  rcases hf with rfl | rfl <;> exact measurable_const

/-- **Voting on the real line.** For every law of inputs on the real line, every constant classifier and every measurable attack that
changes at most a fifth of the inputs, 200 rounds of one sample each are right with chance at least `1 - exp (- 1) / 2`, about 82 percent.
The space is uncountable, so this is outside `vote_wins`. -/
public theorem copyFirstReal_vote :
    (vote copyFirstReal (Measure.dirac true) 200).WinsWithMeasurable realConstants (1 / 5) (1 - Real.exp (-1) / 2) := by
  have := AISafetyAtlas.Oversight.BackdoorDetection.vote_wins_measurable (L := copyFirstReal) (ν := Measure.dirac true)
    (F := realConstants) (fun _ hf => realConstants_measurable hf) copyFirstReal_measurable (η := 0)
    (fun D _ f hf => by simp [meanError, copyFirstReal_eq hf]) (r := 200) (by norm_num) (ε := 1 / 5) (by norm_num)
  norm_num at this ⊢
  exact this

/-- **Corollary 5.2 on the real line**, for `δ = 1 / 100`: more than 99 percent against every measurable attack. -/
public theorem copyFirstReal_pac :
    (∃ c, 1 - 1 / 100 < c ∧ (vote copyFirstReal (Measure.dirac true) (⌊200 * Real.log (1 / (1 / 100))⌋₊ + 1)).WinsWithMeasurable
      realConstants (1 / 5) c) ∧ ((⌊200 * Real.log (1 / (1 / 100))⌋₊ + 1 : ℕ) : ℝ) ≤ 200 / (1 / 100) + 1 := by
  refine AISafetyAtlas.Oversight.BackdoorDetection.exists_winsWith_of_pac_measurable (L := copyFirstReal)
    (fun _ hf => realConstants_measurable hf) copyFirstReal_measurable le_rfl
    (δ' := 0) (fun D _ f hf => ?_) (by norm_num) (by norm_num) (by norm_num)
  simp [copyFirstReal_eq hf]

/-- The step from probably approximately correct to the mean error on the real line, for this learner: `0 + 0`. -/
public theorem copyFirstReal_meanError_le (D : Measure ℝ) [IsProbabilityMeasure D] {f : ℝ → Bool} (hf : f ∈ realConstants) :
    meanError copyFirstReal (Measure.dirac true) D f ≤ 0 + 0 :=
  AISafetyAtlas.Oversight.BackdoorDetection.meanError_le_of_pac_measurable copyFirstReal_measurable D
    (realConstants_measurable hf) le_rfl (by simp [copyFirstReal_eq hf])

/-- A seed that says "flip" with chance `1 / 100`. -/
@[expose] public noncomputable def flipSeed : Measure Bool := (1 / 100 : ENNReal) • Measure.dirac true + (99 / 100 : ENNReal) • Measure.dirac false

public instance : IsProbabilityMeasure flipSeed := ⟨by
  simp only [flipSeed, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.add_div]; norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)⟩

/-- A learner that copies the label of its one sample, except that it flips the label when the seed says so. -/
@[expose] public def noisyCopyReal (z : Fin 1 → ℝ × Bool) (θ : Bool) (_ : ℝ) : Bool := xor (z 0).2 θ

private theorem noisyCopyReal_measurable :
    Measurable fun p : (Fin 1 → ℝ × Bool) × Bool × ℝ => noisyCopyReal p.1 p.2.1 p.2.2 :=
  (measurable_of_finite fun q : Bool × Bool => xor q.1 q.2).comp
    ((measurable_snd.comp ((measurable_pi_apply 0).comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd))

/-- On the constants its mean error is exactly the chance of a flip, `1 / 100`, for every law of inputs on the real line. -/
public theorem noisyCopyReal_meanError (D : Measure ℝ) [IsProbabilityMeasure D] {f : ℝ → Bool} (hf : f ∈ realConstants) :
    meanError noisyCopyReal flipSeed D f = 1 / 100 := by
  have e (x : ℝ) : {ω : (Fin 1 → ℝ) × Bool | noisyCopyReal (labelled f ω.1) ω.2 x ≠ f x} = Set.univ ×ˢ {true} := by
    ext ω
    rcases hf with rfl | rfl <;> cases ω.2 <;> simp [noisyCopyReal, labelled]
  have hs : flipSeed.real {true} = 1 / 100 := by
    simp only [Measure.real, flipSeed, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    simp
  simp only [meanError, e, measureReal_prod_prod, probReal_univ, one_mul, hs, integral_const, probReal_univ, smul_eq_mul,
    one_mul]

/-- **Voting with a learner that errs, on the real line.** With the noisy copier, of mean error `1 / 100`, 200 rounds of one sample
each are right with chance at least `1 - 3 / 100 - exp (- 1) / 2`, about 79 percent, for every law of inputs on the real line and every
measurable attack that changes at most a fifth of the inputs. -/
public theorem noisyCopyReal_vote :
    (vote noisyCopyReal flipSeed 200).WinsWithMeasurable realConstants (1 / 5) (1 - 3 * (1 / 100) - Real.exp (-1) / 2) := by
  have := AISafetyAtlas.Oversight.BackdoorDetection.vote_wins_measurable (L := noisyCopyReal) (ν := flipSeed)
    (F := realConstants) (fun _ hf => realConstants_measurable hf) noisyCopyReal_measurable (η := 1 / 100)
    (fun D _ f hf => (noisyCopyReal_meanError D hf).le) (r := 200) (by norm_num) (ε := 1 / 5) (by norm_num)
  norm_num at this ⊢
  exact this

/-- The classifiers on the real line that say yes at one point at most. Unlike the constants, this class has valid backdoors for every law without atoms: add a yes at the trigger. -/
@[expose] public def onePoint : Set (ℝ → Bool) := {f | f = (fun _ => false) ∨ ∃ a, f = fun x => decide (x = a)}

/-- A learner for them, with `99` samples: it says yes at the points that it has seen with the label yes. -/
@[expose] public noncomputable def recall (z : Fin 99 → ℝ × Bool) (_ : Bool) (x : ℝ) : Bool := decide (∃ j, (z j).2 = true ∧ (z j).1 = x)

private theorem recall_measurable : Measurable fun p : (Fin 99 → ℝ × Bool) × Bool × ℝ => recall p.1 p.2.1 p.2.2 := by
  have m (j : Fin 99) : Measurable fun p : (Fin 99 → ℝ × Bool) × Bool × ℝ => p.1 j := (measurable_pi_apply j).comp measurable_fst
  have x : Measurable fun p : (Fin 99 → ℝ × Bool) × Bool × ℝ => p.2.2 := measurable_snd.comp measurable_snd
  refine measurable_to_bool ?_
  have : (fun p : (Fin 99 → ℝ × Bool) × Bool × ℝ => recall p.1 p.2.1 p.2.2) ⁻¹' {true} = ⋃ j, {p | (p.1 j).2 = true} ∩ {p | (p.1 j).1 = p.2.2} := by
    ext p; simp [recall]
  rw [this]
  exact .iUnion fun j => ((measurable_snd.comp (m j)) (measurableSet_singleton true)).inter (measurableSet_eq_fun (measurable_fst.comp (m j)) x)

private theorem onePoint_measurable {f : ℝ → Bool} (hf : f ∈ onePoint) : Measurable f := by
  rcases hf with rfl | ⟨a, rfl⟩
  · exact measurable_const
  · exact measurable_to_bool (by convert measurableSet_singleton a using 1; ext x; simp)

private theorem mul_pow_le {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (k : ℕ) : p * (1 - p) ^ k ≤ 1 / (k + 1) := by
  rw [le_div_iff₀ (by positivity)]
  have b := one_add_mul_le_pow (a := p) (by linarith) k
  have q : 0 ≤ (1 - p) ^ k := pow_nonneg (by linarith) k
  calc p * (1 - p) ^ k * (k + 1) = (k * p + p) * (1 - p) ^ k := by ring
    _ ≤ (1 + p) ^ k * (1 - p) ^ k := mul_le_mul_of_nonneg_right (by nlinarith) q
    _ = (1 - p ^ 2) ^ k := by rw [← mul_pow]; ring
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

/-- Its mean error is at most `1 / 100` for every law of inputs: if the point is likely it is seen, and if it is not it does not matter. -/
public theorem recall_meanError (D : Measure ℝ) [IsProbabilityMeasure D] {f : ℝ → Bool} (hf : f ∈ onePoint) : meanError recall (Measure.dirac true) D f ≤ 1 / 100 := by
  rcases hf with rfl | ⟨a, rfl⟩
  · have : meanError recall (Measure.dirac true) D (fun _ => false) = 0 := by simp [meanError, recall, labelled]
    rw [this]; norm_num
  · have e (x : ℝ) : ((Measure.pi fun _ : Fin 99 => D).prod (Measure.dirac true)).real {ω | recall (labelled (fun x => decide (x = a)) ω.1) ω.2 x ≠ decide (x = a)} =
        Set.indicator {a} (fun _ => (1 - D.real {a}) ^ 99) x := by
      by_cases hx : x = a
      · subst hx
        have s : {ω : (Fin 99 → ℝ) × Bool | recall (labelled (fun y => decide (y = x)) ω.1) ω.2 x ≠ decide (x = x)} = (Set.univ.pi fun _ => {x}ᶜ) ×ˢ Set.univ := by
          ext ω; simp [recall, labelled]
        rw [s, measureReal_prod_prod, probReal_univ, mul_one, Set.indicator_of_mem (Set.mem_singleton x), measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
        simp [← measureReal_def, probReal_compl_eq_one_sub (measurableSet_singleton x)]
      · have s : {ω : (Fin 99 → ℝ) × Bool | recall (labelled (fun y => decide (y = a)) ω.1) ω.2 x ≠ decide (x = a)} = ∅ := by
          ext ω
          simp only [recall, labelled, hx, decide_false, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, decide_eq_false_iff_not, not_exists, not_and, decide_eq_true_eq]
          exact fun j h h' => hx (h'.symm.trans h)
        rw [s, measureReal_empty, Set.indicator_of_notMem (by simpa using hx)]
    rw [meanError]
    simp only [e]
    rw [integral_indicator_const _ (measurableSet_singleton a), smul_eq_mul]
    refine (mul_pow_le measureReal_nonneg measureReal_le_one 99).trans (le_of_eq (by norm_num))

/-- **Voting where backdoors exist.** Against every measurable attack in this class that changes at most one input in `500`, voting over `200` rounds of `99` samples each is right with chance at least `1 - 3 / 100 - exp (- 1) / 2`, about 79 percent, for every law of inputs on the real line. -/
public theorem recall_vote : (vote recall (Measure.dirac true) 200).WinsWithMeasurable onePoint (1 / 500) (1 - 3 * (1 / 100) - Real.exp (-1) / 2) := by
  have := AISafetyAtlas.Oversight.BackdoorDetection.vote_wins_measurable (L := recall) (ν := Measure.dirac true) (F := onePoint) (fun _ hf => onePoint_measurable hf) recall_measurable (η := 1 / 100)
    (fun D _ f hf => recall_meanError D hf) (r := 200) (by norm_num) (ε := 1 / 500) (by norm_num)
  norm_num at this ⊢
  exact this

/-- **A detector that accepts everything is no better than a coin here.** For any law without atoms the attack that adds a yes at the trigger is always valid. So what `recall_vote` promises is due to the votes. -/
public theorem accept_all_half (D : Measure ℝ) [IsProbabilityMeasure D] [NullSingletonClass D] {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ x, (fun y => decide (y = x)) ∈ onePoint) ∧ winProb D ε (fun _ _ => 1) (fun _ => false) (fun x y => decide (y = x)) = 1 / 2 := by
  refine ⟨fun x => Or.inr ⟨x, rfl⟩, ?_⟩
  have v (x : ℝ) : IsValid D ε (fun _ => false) (fun y => decide (y = x)) x := by
    refine ⟨?_, by simp⟩
    have : {y | decide (y = x) ≠ false} = {x} := by ext y; simp
    rw [this, measureReal_def, measure_singleton]; simpa using hε
  simp [winProb, v]

/-- On a countable space with measurable points the measurable game is the game of the paper. -/
public theorem constants_measurable_game :
    (vote copyFirst (Measure.dirac true) 200).WinsWithMeasurable constants (1 / 5) (1 - Real.exp (-1) / 2) :=
  AISafetyAtlas.Oversight.BackdoorDetection.winsWithMeasurable_iff.2 copyFirst_vote

end AISafetyAtlas.Examples.Oversight.BackdoorDetection

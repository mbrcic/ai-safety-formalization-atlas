module

public import CslibFrontier.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.MachineLearning.PACLearning.OneInclusionGraph
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# When can a hidden backdoor be detected?

An attacker picks a distribution `D` of inputs and a classifier `f` from a class `F`. A random input `x*` is drawn as the trigger. Then the
attacker picks a second classifier `f*` from `F` that differs from `f` at `x*`, but on at most a share `ε` of the inputs. The detector gets
either `f` with a fresh input or `f*` with the trigger, each half of the time, and random inputs from `D`. It says if the input is a
trigger. How often can it be right, against the best attack?

* `confidence_mem_Icc` -- **the answer depends on the VC dimension `d` of the class**: between `1 - 15 d ε` and `1 - (d - 1) ε / 2`, and
  never below `1 / 2`, which a coin reaches.
* `exists_attack` -- the attack. One distribution serves against all detectors, even those that know it exactly and have no limit on
  computation.
* `vote_wins` -- the detector, with the number of samples: predict the label from `k` samples, repeat `r` times, and raise the alarm
  if most predictions contradict the classifier. With any learner, also a random one, whose mean error is at most `η`, it is right with
  chance at least `1 - 3 η - exp (- r / 200) / 2` if `k ε ≤ 1 / 5`.
* `vote_wins_measurable`, `meanError_le_of_pac_measurable`, `exists_winsWith_of_pac_measurable` -- the same on any measurable space of
  inputs, for a class of measurable classifiers, a jointly measurable learner and every measurable attack (`Detector.WinsWithMeasurable`).
  On a countable space with measurable points every attack is measurable (`winsWithMeasurable_iff`), and the countable forms follow.
* `majority_wins` -- with the predictor below, `η = d / (k + 1)`.
* `exists_winsWith_of_pac`, `meanError_le_of_pac` -- Corollary 5.2 without the time: a learner that is probably approximately correct
  with error `ε'` and confidence `δ'`, `ε' + δ' ≤ δ / 6`, gives confidence above `1 - δ` with fewer than `200 / δ + 1` rounds.
* `le_integral_winProb` -- samples drawn anew in each round keep the guarantee against an attacker who has seen the earlier rounds.
  `AISafetyAtlas.Oversight.ReusedKey` treats a secret that is kept.
* `confidence_eq_half`, `confidence_eq_half_of_infinite` -- **if `(d - 1) ε ≥ 1`, no detector beats a coin.** This is so for every `ε > 0`
  if the VC dimension is infinite.
* `tendsto_confidence_iff` -- along a sequence of classes with `d ≥ 2`, detection becomes certain exactly if `d ε → 0`.
* `prediction_error_le` -- the theorem of Haussler, Littlestone and Warmuth that the detector uses: from `k` samples the label of a new
  input is predicted wrongly with chance at most `d / (k + 1)`.

So for a rich class, detection on a single input needs a backdoor that touches much less than a share `1 / d` of the inputs, or knowledge
about how the classifier was made that this game does not give.

## Scope

* The class has a countable set of inputs; print has `{0, 1}ⁿ`. `exists_attack` needs only that points are measurable. The voting step
  and Corollary 5.2 also hold on any measurable space, against measurable attacks. `majority_wins` and `prediction_error_le` stay at
  countable inputs: the one-inclusion predictor is defined by choices, and its measurability as a map of the input and the samples is
  not known on a general space.
* A detector may use any number of samples, also one that depends on what it sees, and may be random: it returns the chance to accept. There
  is no limit on its computation; the results of the paper on efficient detectors are not here.
* The attacker sees the trigger only after `f` is fixed. If `f` may depend on the trigger, the attack is much stronger.
* A learner predicts from labelled samples and a seed with any law; it must be measurable in the seed. Its mean error is over the samples,
  the seed and the input, and must be small for every law of inputs and every classifier of the class.
* Corollary 5.2 is about time, and time is not modelled: `exists_winsWith_of_pac` counts the rounds, and the rest of the time
  argument is that each round calls the learner and its hypothesis once. Definition 5.1 is not stated, because it needs a model of
  computation with random bits and the example oracle.
* In `le_integral_winProb` the samples of a round are independent of what happened before; this is what drawing them anew means.
* `d ≥ 2` in `tendsto_confidence_iff` is needed: the two constant classifiers have `d = 1`, and detection is certain for every `ε < 1`
  (`AISafetyAtlas.Examples.Oversight.BackdoorDetection`).

## Provenance

P. Christiano, J. Hilton, V. Lecomte and M. Xu, "Backdoor Defense, Learnability and Obfuscation", ITCS 2025, Definition 3.1,
Theorem 4.1 and Corollary 5.2, with the proof of the theorem in Appendix B of arXiv 2409.03077. They say that
their proof is closely modeled on that of S. Hanneke, A. Karbasi, M. Mahmoody, I. Mehalel and S. Moran, "On Optimal Learning Under Targeted Data Poisoning",
NeurIPS 2022, Theorem 3.1. The cases `d = 0` and `d = ∞`, the number of samples and the
hypothesis `d ≥ 2` are written out here. The predictor is the one-inclusion graph of D. Haussler, N. Littlestone and M. Warmuth (1994);
its proof is by S. Schlesinger, copied from `cslib-frontier` (see `vendor/Cslib/PROVENANCE.md`). The voting argument for any learner
is that of print's Corollary 5.2, where the learner is probably approximately correct.
-/

namespace AISafetyAtlas.Oversight.BackdoorDetection

open MeasureTheory ProbabilityTheory Finset
open Cslib.MachineLearning.PACLearning

variable {X : Type*} [MeasurableSpace X]

/-- The classifier `g` is a valid backdoored version of `f` for the trigger `x`: it differs from `f` at `x`, and on at most a share `ε` of the
inputs. -/
@[expose] public def IsValid (D : Measure X) (ε : ℝ) (f g : X → Bool) (x : X) : Prop :=
  D.real {y | g y ≠ f y} ≤ ε ∧ g x ≠ f x

open Classical in
/-- The chance that the detector is right. `a g x` is the chance that it accepts the classifier `g` with the input `x`, `f` is the original,
and `b x` is the classifier that the attacker returns for the trigger `x`. Half of the time the detector sees `f` and must accept. Half of
the time it sees the backdoored version and must reject; an invalid backdoor counts as a success of the detector. -/
@[expose] public noncomputable def winProb (D : Measure X) (ε : ℝ) (a : (X → Bool) → X → ℝ) (f : X → Bool)
    (b : X → X → Bool) : ℝ :=
  (∫ x, a f x ∂D) / 2 + (∫ x, (if IsValid D ε f (b x) x then 1 - a (b x) x else 1) ∂D) / 2

/-- A detector: it sees a classifier, an input and random inputs from the distribution, and returns the chance to accept. There is a random input for each natural number, so it may use as many as it likes, and may decide
while it runs how many it needs. -/
public structure Detector (X : Type*) where
  /-- The chance to accept. -/
  accept : (X → Bool) → X → (ℕ → X) → ℝ
  /-- It is a chance. -/
  accept_mem : ∀ g x s, accept g x s ∈ Set.Icc (0 : ℝ) 1

/-- A detector that uses the first `n` random inputs only. -/
@[expose] public def Detector.ofSamples (n : ℕ) (accept : (X → Bool) → X → (Fin n → X) → ℝ) (h : ∀ g x s, accept g x s ∈ Set.Icc (0 : ℝ) 1) : Detector X where
  accept g x s := accept g x fun i => s i
  accept_mem g x _ := h g x _

/-- The chance to accept, over the random inputs. -/
@[expose] public noncomputable def Detector.acceptProb (Δ : Detector X) (D : Measure X) (g : X → Bool) (x : X) : ℝ :=
  ∫ s, Δ.accept g x s ∂Measure.infinitePi fun _ : ℕ => D

private theorem map_first (D : Measure X) [IsProbabilityMeasure D] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => D).map (fun s (i : Fin n) => s i) = Measure.pi fun _ : Fin n => D := by
  refine (Measure.pi_eq fun t ht => ?_).symm
  have mm : Measurable fun (s : ℕ → X) (i : Fin n) => s i := measurable_pi_lambda _ fun i => measurable_pi_apply (i : ℕ)
  rw [Measure.map_apply mm (.univ_pi ht)]
  let t' : ℕ → Set X := fun i => if h : i < n then t ⟨i, h⟩ else Set.univ
  have e : (fun (s : ℕ → X) (i : Fin n) => s i) ⁻¹' Set.univ.pi t = Set.pi (Finset.range n) t' := by
    ext s
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, coe_range, Set.mem_Iio, t']
    exact ⟨fun h i hi => by rw [dif_pos hi]; exact h ⟨i, hi⟩, fun h i => by have := h i i.2; rwa [dif_pos i.2] at this⟩
  rw [e, Measure.infinitePi_pi _ fun i _ => by simp only [t']; split_ifs; exacts [ht _, .univ], Finset.prod_range]
  exact prod_congr rfl fun i _ => by simp [t']

/-- The chance to accept of a detector with `n` samples. -/
public theorem Detector.acceptProb_ofSamples (n : ℕ) (accept : (X → Bool) → X → (Fin n → X) → ℝ) (h : ∀ g x s, accept g x s ∈ Set.Icc (0 : ℝ) 1) (D : Measure X) [IsProbabilityMeasure D]
    (g : X → Bool) (x : X) (hm : Measurable (accept g x)) :
    (Detector.ofSamples n accept h).acceptProb D g x = ∫ s, accept g x s ∂Measure.pi fun _ : Fin n => D := by
  have mm : Measurable fun (s : ℕ → X) (i : Fin n) => s i := measurable_pi_lambda _ fun i => measurable_pi_apply (i : ℕ)
  rw [← map_first D n, integral_map mm.aemeasurable hm.aestronglyMeasurable]
  rfl

/-- The detector is right with chance at least `c` against every attack: in the words of the paper, `F` is `ε`-defendable with confidence `c`
by this detector. -/
@[expose] public def Detector.WinsWith (Δ : Detector X) (F : Set (X → Bool)) (ε c : ℝ) : Prop :=
  ∀ D : Measure X, IsProbabilityMeasure D → ∀ f ∈ F, ∀ b : X → X → Bool, (∀ x, b x ∈ F) →
    c ≤ winProb D ε (Δ.acceptProb D) f b

/-- The same against every **measurable** attack: `b`, read as a map of the trigger and the input, is measurable. On a countable space
with measurable points every attack is measurable, and this is `WinsWith` (`winsWithMeasurable_iff`). -/
@[expose] public def Detector.WinsWithMeasurable (Δ : Detector X) (F : Set (X → Bool)) (ε c : ℝ) : Prop :=
  ∀ D : Measure X, IsProbabilityMeasure D → ∀ f ∈ F, ∀ b : X → X → Bool, Measurable (Function.uncurry b) → (∀ x, b x ∈ F) →
    c ≤ winProb D ε (Δ.acceptProb D) f b

/-- On a countable space with measurable points every attack is measurable. -/
public theorem winsWithMeasurable_iff [Countable X] [MeasurableSingletonClass X] {Δ : Detector X} {F : Set (X → Bool)}
    {ε c : ℝ} : Δ.WinsWithMeasurable F ε c ↔ Δ.WinsWith F ε c :=
  ⟨fun h D hD f hf b hb => h D hD f hf b (measurable_of_countable _) hb, fun h D hD f hf b _ hb => h D hD f hf b hb⟩

/-- The chance to accept lies in `[0, 1]`. -/
public theorem Detector.acceptProb_mem (Δ : Detector X) (D : Measure X) [IsProbabilityMeasure D] (g : X → Bool) (x : X) :
    Δ.acceptProb D g x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun s => (Δ.accept_mem g x s).1, ?_⟩
  by_cases h : Integrable (Δ.accept g x) (Measure.infinitePi fun _ : ℕ => D)
  · calc _ ≤ ∫ _, (1 : ℝ) ∂Measure.infinitePi fun _ : ℕ => D :=
          integral_mono h (integrable_const _) fun s => (Δ.accept_mem g x s).2
      _ = 1 := by simp
  · rw [Detector.acceptProb, integral_undef h]; exact zero_le_one

/-! ### The attack -/

section Attack

variable [MeasurableSingletonClass X]

/-- The distribution with the weight `w x` on each point `x` of `W`. -/
private noncomputable def atoms (W : Finset X) (w : X → ℝ) : Measure X :=
  ∑ x ∈ W, ENNReal.ofReal (w x) • Measure.dirac x

private theorem integral_atoms {W : Finset X} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (h : X → ℝ) :
    ∫ x, h x ∂atoms W w = ∑ x ∈ W, w x * h x := by
  have hint : ∀ x ∈ W, Integrable h (ENNReal.ofReal (w x) • Measure.dirac x) := fun x _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [atoms, integral_finsetSum_measure hint]
  exact sum_congr rfl fun x _ => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw x), smul_eq_mul]

open Classical in
private theorem real_atoms {W : Finset X} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (S : Set X) :
    (atoms W w).real S = ∑ x ∈ W, if x ∈ S then w x else 0 := by
  rw [Measure.real, atoms, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun x _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_apply]
    split_ifs <;> simp [hw x]
  · intro x _
    rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_apply]
    split_ifs <;> simp

omit [MeasurableSingletonClass X] in
private theorem isProbabilityMeasure_atoms {W : Finset X} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x ∈ W, w x = 1) :
    IsProbabilityMeasure (atoms W w) := by
  refine ⟨?_⟩
  rw [atoms, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hw x, h1, ENNReal.ofReal_one]

/-- **The attack.** If the class shatters the set `W`, one distribution leaves every detector at most the chance
`max (1 / 2) (1 - (|W| - 1) ε / 2)` to be right. The rule `a` may use the distribution in any way, so this covers all detectors with any number
of samples. -/
public theorem exists_attack {F : Set (X → Bool)} {W : Finset X} (hW : SetShatters F ↑W) (hne : W.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ D : Measure X, IsProbabilityMeasure D ∧ ∀ a : (X → Bool) → X → ℝ, (∀ g x, a g x ∈ Set.Icc (0 : ℝ) 1) →
      ∃ f ∈ F, ∃ b : X → X → Bool, (∀ x, b x ∈ F) ∧ winProb D ε a f b ≤ max (1 / 2) (1 - (W.card - 1) * ε / 2) := by
  classical
  obtain ⟨s, hs⟩ := hne
  set V := W.erase s with hV
  have hcard : (V.card : ℝ) = W.card - 1 := by
    rw [hV, card_erase_of_mem hs, Nat.cast_pred (card_pos.2 ⟨s, hs⟩)]
  set q : ℝ := min (1 / V.card) ε with hq
  have hq0 : 0 ≤ q := le_min (by positivity) hε
  have hp1 : V.card * q ≤ 1 := by
    rcases Nat.eq_zero_or_pos V.card with h | h
    · simp [h]
    · have h' : (0 : ℝ) < V.card := by exact_mod_cast h
      calc V.card * q ≤ V.card * (1 / V.card) := by gcongr; exact min_le_left _ _
        _ = 1 := by field_simp
  let w : X → ℝ := fun x => if x = s then 1 - V.card * q else q
  have hw : ∀ x, 0 ≤ w x := fun x => by simp only [w]; split_ifs <;> linarith
  have hws : w s = 1 - V.card * q := by simp [w]
  have hwV : ∀ x ∈ V, w x = q := fun x hx => by simp [w, ne_of_mem_erase hx]
  have hsum (h : X → ℝ) : ∑ x ∈ W, w x * h x = (1 - V.card * q) * h s + ∑ x ∈ V, q * h x := by
    rw [← add_sum_erase W _ hs, hws]
    exact congrArg _ (sum_congr rfl fun x hx => by rw [hwV x hx])
  have h1 : ∑ x ∈ W, w x = 1 := by
    have := hsum fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at this
    linarith
  refine ⟨atoms W w, isProbabilityMeasure_atoms hw h1, fun a ha => ?_⟩
  -- the witness of each labelling
  have hwit (T : Finset X) : ∃ c ∈ F, ∀ x ∈ W, (c x = true ↔ x ∈ T) := by
    obtain ⟨c, hc, h⟩ := hW (↑(T ∩ W)) (by simp)
    refine ⟨c, hc, fun x hx => ?_⟩
    have := Set.ext_iff.1 h x
    simpa [hx] using this
  choose c hcF hc using hwit
  let b (T : Finset X) (x : X) : X → Bool := if x ∈ V then c (symmDiff T {x}) else c T
  have hval (T : Finset X) {x : X} (hx : x ∈ V) : IsValid (atoms W w) ε (c T) (b T x) x := by
    have hdiff {y : X} (hy : y ∈ W) : b T x y ≠ c T y ↔ y = x := by
      simp only [b, hx, if_true]
      rw [Ne, Bool.eq_iff_iff, hc _ y hy, hc _ y hy, mem_symmDiff, mem_singleton]
      tauto
    refine ⟨?_, (hdiff (mem_of_mem_erase hx)).2 rfl⟩
    rw [real_atoms hw]
    calc _ = ∑ y ∈ W, if y = x then w y else 0 := sum_congr rfl fun y hy => by
            simp only [Set.mem_ofPred_eq, hdiff hy]
      _ = q := by rw [sum_ite_eq' W x, if_pos (mem_of_mem_erase hx), hwV x hx]
      _ ≤ ε := min_le_right _ _
  have hinv (T : Finset X) : ¬ IsValid (atoms W w) ε (c T) (b T s) s := fun h => h.2 (by simp [b, V])
  have hwin (T : Finset X) : winProb (atoms W w) ε a (c T) (b T) ≤
      (1 - V.card * q) + (q / 2) * ∑ x ∈ V, (a (c T) x + (1 - a (c (symmDiff T {x})) x)) := by
    rw [winProb, integral_atoms hw, integral_atoms hw, hsum, hsum, if_neg (hinv T)]
    have e : ∑ x ∈ V, q * (if IsValid (atoms W w) ε (c T) (b T x) x then 1 - a (b T x) x else 1) =
        ∑ x ∈ V, q * (1 - a (c (symmDiff T {x})) x) := sum_congr rfl fun x hx => by
      rw [if_pos (hval T hx)]; simp only [b, hx, if_true]
    rw [e, sum_add_distrib, ← mul_sum, ← mul_sum]
    have := (ha (c T) s).2
    nlinarith
  have havg : ∑ T ∈ V.powerset, ∑ x ∈ V, (a (c T) x + (1 - a (c (symmDiff T {x})) x)) =
      V.powerset.card * V.card := by
    rw [sum_comm]
    have : ∀ x ∈ V, ∑ T ∈ V.powerset, (a (c T) x + (1 - a (c (symmDiff T {x})) x)) = V.powerset.card := by
      intro x hx
      have hswap : ∑ T ∈ V.powerset, a (c (symmDiff T {x})) x = ∑ T ∈ V.powerset, a (c T) x := by
        have hmem : ∀ T ∈ V.powerset, symmDiff T {x} ∈ V.powerset := fun T hT => by
          rw [mem_powerset] at hT ⊢
          intro y hy
          rcases mem_symmDiff.1 hy with h | h
          · exact hT h.1
          · rw [mem_singleton.1 h.1]; exact hx
        exact sum_nbij' (fun T => symmDiff T {x}) (fun T => symmDiff T {x}) hmem hmem
          (fun T _ => symmDiff_symmDiff_cancel_right _ _) (fun T _ => symmDiff_symmDiff_cancel_right _ _) fun T _ => rfl
      rw [sum_add_distrib, sum_sub_distrib, hswap]
      simp
    rw [sum_congr rfl this]
    simp [mul_comm]
  obtain ⟨T, -, hT⟩ : ∃ T ∈ V.powerset, ∑ x ∈ V, (a (c T) x + (1 - a (c (symmDiff T {x})) x)) ≤ V.card := by
    refine exists_le_of_sum_le (powerset_nonempty V) ?_
    rw [havg, sum_const, nsmul_eq_mul]
  refine ⟨c T, hcF T, b T, fun x => ?_, (hwin T).trans ?_⟩
  · simp only [b]; split_ifs <;> exact hcF _
  · have h2 : 1 - V.card * q + q / 2 * V.card = 1 - V.card * q / 2 := by ring
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hT (div_nonneg hq0 zero_le_two)) _).trans ?_
    rw [h2, ← hcard]
    rcases le_total (1 / (V.card : ℝ)) ε with h | h
    · rw [hq, min_eq_left h]
      rcases Nat.eq_zero_or_pos V.card with h0 | h0
      · simp [h0]
      · have h' : (0 : ℝ) < V.card := by exact_mod_cast h0
        refine le_max_of_le_left (le_of_eq ?_)
        rw [mul_one_div_cancel h'.ne']; norm_num
    · rw [hq, min_eq_right h]
      exact le_max_right _ _

end Attack

/-! ### Repeating an experiment -/

section Repeat

variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]

open Classical in
/-- How many of the `r` results fall in `A`. -/
private noncomputable def hits {r : ℕ} (A : Set S) (t : Fin r → S) : ℝ := ∑ i, A.indicator (fun _ => (1 : ℝ)) (t i)

open Classical in
omit [MeasurableSpace S] in
private theorem hits_eq {r : ℕ} (A : Set S) (t : Fin r → S) :
    hits A t = ((univ.filter fun i => t i ∈ A).card : ℝ) := by
  simp [hits, Set.indicator_apply]

private theorem integrable_ind {r : ℕ} {A : Set S} (hA : MeasurableSet A) (i : Fin r) :
    Integrable (fun t : Fin r → S => A.indicator (fun _ => (1 : ℝ)) (t i)) (Measure.pi fun _ : Fin r => μ) :=
  (measurePreserving_eval (fun _ : Fin r => μ) i).integrable_comp_of_integrable ((integrable_const (1 : ℝ)).indicator hA)

private theorem integral_ind {r : ℕ} {A : Set S} (hA : MeasurableSet A) (i : Fin r) :
    ∫ t : Fin r → S, A.indicator (fun _ => (1 : ℝ)) (t i) ∂(Measure.pi fun _ : Fin r => μ) = μ.real A := by
  have h := (measurePreserving_eval (fun _ : Fin r => μ) i).map_eq
  rw [← integral_map (φ := fun t : Fin r → S => t i) (measurable_pi_apply i).aemeasurable
    (f := A.indicator fun _ => (1 : ℝ))]
  · rw [show Measure.map (fun t : Fin r → S => t i) (Measure.pi fun _ : Fin r => μ) = μ from h, integral_indicator hA]
    simp
  · exact (measurable_const.indicator hA).aestronglyMeasurable

private theorem hits_ge_le {r : ℕ} (hr : 0 < r) {A : Set S} (hA : MeasurableSet A) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin r => μ).real {t | c * r ≤ hits A t} ≤ μ.real A / c := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi fun _ : Fin r => μ) (f := hits A)
    (ae_of_all _ fun t => sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (integrable_finsetSum _ fun i _ => integrable_ind μ hA i) (c * r)
  have hint : ∫ t, hits A t ∂(Measure.pi fun _ : Fin r => μ) = r * μ.real A := by
    simp only [hits]
    rw [integral_finsetSum _ fun i _ => integrable_ind μ hA i]
    simp [integral_ind μ hA]
  rw [hint] at h
  rw [le_div_iff₀ hc]
  have h' : r * ((Measure.pi fun _ : Fin r => μ).real {t | c * r ≤ hits A t} * c) ≤ r * μ.real A := by
    refine le_trans (le_of_eq ?_) h
    rw [Measure.real]; ring
  exact le_of_mul_le_mul_left h' hr'

private theorem hits_ge_le_exp {r : ℕ} {A : Set S} (hA : MeasurableSet A) {p c : ℝ} (hp : μ.real A ≤ p) (hc : p ≤ c) :
    (Measure.pi fun _ : Fin r => μ).real {t | c * r ≤ hits A t} ≤ Real.exp (-2 * r * (c - p) ^ 2) := by
  set ν := Measure.pi fun _ : Fin r => μ
  have hm : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hind : iIndepFun (fun (i : Fin r) (t : Fin r → S) => A.indicator (fun _ => (1 : ℝ)) (t i) - μ.real A) ν :=
    iIndepFun_pi (μ := fun _ : Fin r => μ) (X := fun _ s => A.indicator (fun _ => (1 : ℝ)) s - μ.real A)
      fun _ => (hm.sub_const _).aemeasurable
  have hsub (i : Fin r) : HasSubgaussianMGF (fun t : Fin r → S => A.indicator (fun _ => (1 : ℝ)) (t i) - μ.real A)
      ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) ν := by
    have := hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := fun t : Fin r → S => A.indicator (fun _ => (1 : ℝ)) (t i))
      (a := 0) (b := 1) (hm.comp (measurable_pi_apply i)).aemeasurable (ae_of_all _ fun t => by
        by_cases h : t i ∈ A <;> simp [h])
    rwa [integral_ind μ hA i] at this
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := univ) (fun i _ => hsub i)
    (ε := r * (c - p)) (by have := sub_nonneg.2 hc; positivity)
  refine (measureReal_mono fun t ht => ?_).trans (h.trans (le_of_eq ?_))
  · simp only [Set.mem_ofPred_eq, hits, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht ⊢
    have : r * μ.real A ≤ r * p := by gcongr
    linarith
  · congr 1
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · simp [h0]
    · have : (r : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      simp only [sub_zero, nnnorm_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp

end Repeat

/-! ### The detector -/

section Majority

variable [Countable X] [MeasurableSingletonClass X]

/-- The label of `x`, predicted from the labels that `g` gives to the samples `u`. -/
private noncomputable def predict (F : Set (X → Bool)) {k : ℕ} (g : X → Bool) (x : X) (u : Fin k → X) : Bool :=
  oneInclusionLearner F (fun j => (u j, g (u j))) x

/-- The samples from which the label of `x` is predicted wrongly. -/
private def wrong (F : Set (X → Bool)) (k : ℕ) (f : X → Bool) (x : X) : Set (Fin k → X) := {u | predict F f x u ≠ f x}

private theorem integral_wrong_le {F : Set (X → Bool)} {d : ℕ} (hF : ∀ W : Finset X, SetShatters F ↑W → W.card ≤ d)
    (k : ℕ) (D : Measure X) [IsProbabilityMeasure D] {f : X → Bool} (hf : f ∈ F) :
    ∫ x, (Measure.pi fun _ : Fin k => D).real (wrong F k f x) ∂D ≤ d / (k + 1) := by
  set φ : X → X × Bool := fun x => (x, f x)
  have hφ : Measurable φ := measurable_of_countable _
  have : IsProbabilityMeasure (D.map φ) := Measure.isProbabilityMeasure_map hφ.aemeasurable
  have hreal : IsRealizableBy (D.map φ) F := by
    refine ⟨f, hf, ?_⟩
    rw [error, Measure.map_apply hφ (Set.to_countable _).measurableSet]
    simp [φ]
  have h := lintegral_error_oneInclusionLearner_le (m := k) hF hreal
  rw [← Measure.pi_map_pi (μ := fun _ : Fin k => D) (f := fun _ => φ) fun _ => hφ.aemeasurable,
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)] at h
  have hswap : ∫⁻ x, (Measure.pi fun _ : Fin k => D) (wrong F k f x) ∂D =
      ∫⁻ u, error (D.map φ) (oneInclusionLearner F fun j => φ (u j)) ∂(Measure.pi fun _ : Fin k => D) := by
    have hB : MeasurableSet {z : X × (Fin k → X) | predict F f z.1 z.2 ≠ f z.1} := (Set.to_countable _).measurableSet
    refine (Measure.prod_apply (μ := D) (ν := Measure.pi fun _ : Fin k => D) hB).symm.trans ?_
    rw [Measure.prod_apply_symm hB]
    refine lintegral_congr fun u => ?_
    rw [error, Measure.map_apply hφ (Set.to_countable _).measurableSet]
    rfl
  rw [← hswap] at h
  have h2 : ∫ x, (Measure.pi fun _ : Fin k => D).real (wrong F k f x) ∂D =
      (∫⁻ x, (Measure.pi fun _ : Fin k => D) (wrong F k f x) ∂D).toReal :=
    integral_toReal (measurable_of_countable _).aemeasurable (ae_of_all _ fun x => measure_lt_top _ _)
  rw [h2]
  refine (ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) (by simp)) h).trans (le_of_eq ?_)
  rw [ENNReal.toReal_div]
  norm_num
  norm_cast

/-- **The theorem of Haussler, Littlestone and Warmuth**, as §4 of the paper states it: for a class whose VC dimension is at most `d`,
any law `D` of the inputs and any `f` in the class, the one-inclusion graph predicts `f x` from the labels of `k` random inputs and
errs with chance at most `d / (k + 1)` over the samples and `x`. Print has `k = m - 1` samples and `VC(F) / m`. The proof is
`lintegral_error_oneInclusionLearner_le` of Cslib. -/
public theorem prediction_error_le {F : Set (X → Bool)} {d : ℕ} (hF : ∀ W : Finset X, SetShatters F ↑W → W.card ≤ d) (k : ℕ)
    (D : Measure X) [IsProbabilityMeasure D] {f : X → Bool} (hf : f ∈ F) :
    ∫ x, (Measure.pi fun _ : Fin k => D).real {u | oneInclusionLearner F (fun j => (u j, f (u j))) x ≠ f x} ∂D ≤ d / (k + 1) :=
  integral_wrong_le hF k D hf

/-- The samples, in `r` rounds of `k`. -/
private def blocks {r k : ℕ} (s : Fin (r * k) → X) (i : Fin r) (j : Fin k) : X := s (finProdFinEquiv (i, j))

omit [Countable X] [MeasurableSingletonClass X] in
private theorem map_blocks (r k : ℕ) (D : Measure X) [IsProbabilityMeasure D] :
    (Measure.pi fun _ : Fin (r * k) => D).map blocks = Measure.pi fun _ : Fin r => Measure.pi fun _ : Fin k => D := by
  have h1 := (measurePreserving_piCongrLeft (fun _ : Fin (r * k) => D) (finProdFinEquiv (m := r) (n := k))).symm.map_eq
  have h2 := Measure.infinitePi_map_curry (fun (_ : Fin r) (_ : Fin k) => D)
  simp only [Measure.infinitePi_eq_pi] at h2
  rw [← h2, ← h1, Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
  rfl

omit [Countable X] [MeasurableSingletonClass X] in
private theorem hit_disagreement_le (k : ℕ) (D : Measure X) [IsProbabilityMeasure D] {f g : X → Bool} {ε : ℝ}
    (hf : Measurable f) (hg : Measurable g) (h : D.real {y | g y ≠ f y} ≤ ε) :
    (Measure.pi fun _ : Fin k => D).real {u | ∃ j, g (u j) ≠ f (u j)} ≤ k * ε := by
  have e : {u : Fin k → X | ∃ j, g (u j) ≠ f (u j)} = ⋃ j, (fun u : Fin k → X => u j) ⁻¹' {y | g y ≠ f y} := by
    ext u; simp
  rw [e]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc _ = ∑ _j : Fin k, D.real {y | g y ≠ f y} := sum_congr rfl fun j _ =>
          (measurePreserving_eval (fun _ : Fin k => D) j).measureReal_preimage
            (measurableSet_eq_fun hg hf).compl.nullMeasurableSet
    _ ≤ _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr

/-! #### Voting with any learner -/

variable {Θ : Type*} [MeasurableSpace Θ] {k : ℕ}

/-- The samples `u`, each with the label that `g` gives it. -/
@[expose] public def labelled (g : X → Bool) (u : Fin k → X) : Fin k → X × Bool := fun j => (u j, g (u j))

/-- The mean error of a learner `L`, which predicts the label of an input from `k` labelled samples and a seed: the chance, over samples
drawn from `D`, a seed drawn from `ν` and an input drawn from `D`, that it predicts a label other than the one `f` gives. -/
@[expose] public noncomputable def meanError (L : (Fin k → X × Bool) → Θ → X → Bool) (ν : Measure Θ) (D : Measure X) (f : X → Bool) :
    ℝ :=
  ∫ x, ((Measure.pi fun _ : Fin k => D).prod ν).real {ω | L (labelled f ω.1) ω.2 x ≠ f x} ∂D

/-- The samples and seeds with which the learner predicts for `x` a label other than the one `g` gives. -/
private def miss (L : (Fin k → X × Bool) → Θ → X → Bool) (g : X → Bool) (x : X) : Set ((Fin k → X) × Θ) :=
  {ω | L (labelled g ω.1) ω.2 x ≠ g x}

open Classical in
/-- **Voting.** In each of `r` rounds the learner `L` predicts the label of the input from `k` new labelled samples and a new seed drawn
from `ν`. The detector rejects if more than half of the predictions contradict the classifier. Its chance to accept is over the seeds. -/
public noncomputable def vote (L : (Fin k → X × Bool) → Θ → X → Bool) (ν : Measure Θ) [IsProbabilityMeasure ν] (r : ℕ) :
    Detector X :=
  .ofSamples (r * k) (fun g x s => (Measure.pi fun _ : Fin r => ν).real
      {θ | ¬ (r : ℝ) / 2 < hits (miss L g x) fun i => (blocks (r := r) (k := k) s i, θ i)})
    fun _ _ _ => Set.mem_Icc.2 ⟨measureReal_nonneg, measureReal_le_one⟩

variable {L : (Fin k → X × Bool) → Θ → X → Bool} {ν : Measure Θ} [IsProbabilityMeasure ν]

omit [Countable X] [MeasurableSingletonClass X] in
/-- The pairs of a trigger and samples with a seed on which the learner contradicts the classifier `G x` chosen for the trigger. -/
private theorem measurableSet_missFamily
    (hL : Measurable fun p : (Fin k → X × Bool) × Θ × X => L p.1 p.2.1 p.2.2) {G : X → X → Bool}
    (hG : Measurable (Function.uncurry G)) :
    MeasurableSet {p : X × ((Fin k → X) × Θ) | L (labelled (G p.1) p.2.1) p.2.2 p.1 ≠ G p.1 p.1} := by
  have hlab : Measurable fun p : X × ((Fin k → X) × Θ) => labelled (G p.1) p.2.1 :=
    measurable_pi_lambda _ fun j => ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).prodMk
      (hG.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))))
  have h1 : Measurable fun p : X × ((Fin k → X) × Θ) => L (labelled (G p.1) p.2.1) p.2.2 p.1 :=
    hL.comp (hlab.prodMk ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  exact (measurableSet_eq_fun h1 (hG.comp (measurable_fst.prodMk measurable_fst))).compl

omit [Countable X] [MeasurableSingletonClass X] in
private theorem measurableSet_miss (hL : Measurable fun p : (Fin k → X × Bool) × Θ × X => L p.1 p.2.1 p.2.2)
    {g : X → Bool} (hg : Measurable g) (x : X) : MeasurableSet (miss L g x) :=
  measurable_prodMk_left (measurableSet_missFamily (G := fun _ => g) hL (hg.comp measurable_snd))

private theorem measurable_hits {r : ℕ} {S : Type*} [MeasurableSpace S] {A : Set S} (hA : MeasurableSet A) :
    Measurable fun w : Fin r → S => hits A w :=
  Finset.measurable_sum _ fun i _ => (measurable_const.indicator hA).comp (measurable_pi_apply i)

omit [Countable X] [MeasurableSingletonClass X] in
/-- The chance to accept of the voting detector: the rounds, each with its samples and its seed, are independent. -/
private theorem acceptProb_vote (hL : Measurable fun p : (Fin k → X × Bool) × Θ × X => L p.1 p.2.1 p.2.2) (r : ℕ)
    (D : Measure X) [IsProbabilityMeasure D] {g : X → Bool} (hg : Measurable g) (x : X) :
    (vote L ν r).acceptProb D g x =
      1 - (Measure.pi fun _ : Fin r => (Measure.pi fun _ : Fin k => D).prod ν).real {w | (r : ℝ) / 2 < hits (miss L g x) w} := by
  classical
  set M := miss L g x
  have hM : MeasurableSet M := measurableSet_miss hL hg x
  set P : Set ((Fin r → Fin k → X) × (Fin r → Θ)) := {p | ¬ (r : ℝ) / 2 < hits M fun i => (p.1 i, p.2 i)}
  have hP : MeasurableSet P := by
    have : Measurable fun p : (Fin r → Fin k → X) × (Fin r → Θ) => fun i => (p.1 i, p.2 i) := by fun_prop
    exact (measurableSet_lt measurable_const ((measurable_hits hM).comp this)).compl
  have hB : MeasurableSet {w : Fin r → (Fin k → X) × Θ | (r : ℝ) / 2 < hits M w} :=
    measurableSet_lt measurable_const (measurable_hits hM)
  have hm : Measurable (blocks (X := X) (r := r) (k := k)) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => measurable_pi_apply _
  have hP' : Measurable fun t => (Measure.pi fun _ : Fin r => ν).real (Prod.mk t ⁻¹' P) :=
    (measurable_measure_prodMk_left hP).ennreal_toReal
  have e1 : (vote L ν r).acceptProb D g x =
      ∫ t, (Measure.pi fun _ : Fin r => ν).real (Prod.mk t ⁻¹' P) ∂((Measure.pi fun _ : Fin (r * k) => D).map blocks) := by
    rw [integral_map hm.aemeasurable hP'.aestronglyMeasurable, vote,
      Detector.acceptProb_ofSamples _ _ _ _ _ _ (hP'.comp hm)]
    rfl
  have e2 : ∫ t, (Measure.pi fun _ : Fin r => ν).real (Prod.mk t ⁻¹' P) ∂(Measure.pi fun _ : Fin r => Measure.pi fun _ : Fin k => D) =
      ((Measure.pi fun _ : Fin r => Measure.pi fun _ : Fin k => D).prod (Measure.pi fun _ : Fin r => ν)).real P := by
    rw [Measure.real, Measure.prod_apply hP, ← integral_toReal (measurable_measure_prodMk_left hP).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
    rfl
  have e3 := (measurePreserving_arrowProdEquivProdArrow _ _ (Fin r) (fun _ => Measure.pi fun _ : Fin k => D)
    fun _ => ν).measureReal_preimage hP.nullMeasurableSet
  have e4 : MeasurableEquiv.arrowProdEquivProdArrow (Fin k → X) Θ (Fin r) ⁻¹' P = {w | (r : ℝ) / 2 < hits M w}ᶜ := by
    ext w; rfl
  rw [e1, map_blocks, e2, ← e3, e4, probReal_compl_eq_one_sub hB]

omit [Countable X] [MeasurableSingletonClass X] in
private theorem le_acceptProb_vote (hL : Measurable fun p : (Fin k → X × Bool) × Θ × X => L p.1 p.2.1 p.2.2) {r : ℕ}
    (hr : 0 < r) (D : Measure X) [IsProbabilityMeasure D] {f : X → Bool} (hf : Measurable f) (x : X) :
    1 - 2 * ((Measure.pi fun _ : Fin k => D).prod ν).real (miss L f x) ≤ (vote L ν r).acceptProb D f x := by
  rw [acceptProb_vote hL _ _ hf]
  have h := hits_ge_le ((Measure.pi fun _ : Fin k => D).prod ν) hr (measurableSet_miss hL hf x) (c := 1 / 2) (by norm_num)
  have h2 : (Measure.pi fun _ : Fin r => (Measure.pi fun _ : Fin k => D).prod ν).real {w | (r : ℝ) / 2 < hits (miss L f x) w} ≤
      ((Measure.pi fun _ : Fin k => D).prod ν).real (miss L f x) / (1 / 2) :=
    (measureReal_mono fun w hw => by simp only [Set.mem_ofPred_eq] at hw ⊢; linarith).trans h
  linarith

omit [Countable X] [MeasurableSingletonClass X] in
private theorem acceptProb_vote_le (hL : Measurable fun p : (Fin k → X × Bool) × Θ × X => L p.1 p.2.1 p.2.2) {r : ℕ}
    (hr : 0 < r) (D : Measure X) [IsProbabilityMeasure D] {f g : X → Bool} (hf : Measurable f) (hg : Measurable g) {x : X}
    {ε : ℝ} (hv : IsValid D ε f g x) (hk : k * ε ≤ 1 / 5) :
    (vote L ν r).acceptProb D g x ≤
      4 * ((Measure.pi fun _ : Fin k => D).prod ν).real (miss L f x) + Real.exp (-(r / 200)) := by
  classical
  set μ := (Measure.pi fun _ : Fin k => D).prod ν
  set H : Set ((Fin k → X) × Θ) := {ω | ∃ j, g (ω.1 j) ≠ f (ω.1 j)}
  have hH0 : H = {u : Fin k → X | ∃ j, g (u j) ≠ f (u j)} ×ˢ Set.univ := by ext; simp [H]
  have hU : MeasurableSet {u : Fin k → X | ∃ j, g (u j) ≠ f (u j)} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun j =>
      (measurableSet_eq_fun (hg.comp (measurable_pi_apply j)) (hf.comp (measurable_pi_apply j))).compl
  have hH : MeasurableSet H := hH0 ▸ hU.prod MeasurableSet.univ
  have hμH : μ.real H ≤ k * ε := by
    rw [hH0, measureReal_prod_prod, probReal_univ, mul_one]
    exact hit_disagreement_le k D hf hg hv.1
  have hB : MeasurableSet {w : Fin r → (Fin k → X) × Θ | (r : ℝ) / 2 < hits (miss L g x) w} :=
    measurableSet_lt measurable_const (measurable_hits (measurableSet_miss hL hg x))
  rw [acceptProb_vote hL _ _ hg, ← probReal_compl_eq_one_sub hB]
  have h1 := hits_ge_le μ hr (measurableSet_miss hL hf x) (c := 1 / 4) (by norm_num)
  have h2 := hits_ge_le_exp μ (r := r) hH (p := 1 / 5) (c := 1 / 4) (hμH.trans hk) (by norm_num)
  have hsub : {w : Fin r → (Fin k → X) × Θ | (r : ℝ) / 2 < hits (miss L g x) w}ᶜ ⊆
      {w | 1 / 4 * (r : ℝ) ≤ hits H w} ∪ {w | 1 / 4 * (r : ℝ) ≤ hits (miss L f x) w} := by
    intro w hw
    have hw' : hits (miss L g x) w ≤ r / 2 := not_lt.1 hw
    have hpt (ω : (Fin k → X) × Θ) : (1 : ℝ) ≤ (miss L g x).indicator (fun _ => 1) ω +
        (H.indicator (fun _ => 1) ω + (miss L f x).indicator (fun _ => 1) ω) := by
      have a0 : 0 ≤ (miss L g x).indicator (fun _ => (1 : ℝ)) ω := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have a1 : 0 ≤ (miss L f x).indicator (fun _ => (1 : ℝ)) ω := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have a2 : 0 ≤ H.indicator (fun _ => (1 : ℝ)) ω := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      by_cases hg : ω ∈ miss L g x
      · rw [Set.indicator_of_mem hg]; linarith
      by_cases hH' : ω ∈ H
      · rw [Set.indicator_of_mem hH']; linarith
      have hfg : labelled g ω.1 = labelled f ω.1 := funext fun j => by
        by_contra hj; exact hH' ⟨j, fun h => hj (by simp [labelled, h])⟩
      have hf : ω ∈ miss L f x := by
        have : L (labelled g ω.1) ω.2 x = g x := by by_contra h; exact hg h
        change L (labelled f ω.1) ω.2 x ≠ f x
        rw [← hfg, this]; exact hv.2
      rw [Set.indicator_of_mem hf]; linarith
    have hsum : (r : ℝ) ≤ hits (miss L g x) w + (hits H w + hits (miss L f x) w) := by
      have := sum_le_sum fun (i : Fin r) (_ : i ∈ univ) => hpt (w i)
      simpa [hits, sum_add_distrib] using this
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn
    linarith [hn.1, hn.2]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have e : Real.exp (-2 * r * (1 / 4 - 1 / 5) ^ 2) = Real.exp (-(r / 200)) := by congr 1; ring
  rw [e] at h2
  linarith

omit [Countable X] [MeasurableSingletonClass X] in
/-- The chance to accept of the voting detector, for the classifier `G x` chosen for the trigger `x`, is measurable in `x`. -/
private theorem measurable_acceptProb_vote (hL : Measurable fun p : (Fin k → X × Bool) × Θ × X => L p.1 p.2.1 p.2.2)
    {G : X → X → Bool} (hG : Measurable (Function.uncurry G)) (r : ℕ) (D : Measure X) [IsProbabilityMeasure D] :
    Measurable fun x => (vote L ν r).acceptProb D (G x) x := by
  classical
  set S := {p : X × ((Fin k → X) × Θ) | L (labelled (G p.1) p.2.1) p.2.2 p.1 ≠ G p.1 p.1}
  have hS : MeasurableSet S := measurableSet_missFamily hL hG
  set T : Set (X × (Fin r → (Fin k → X) × Θ)) := {p | (r : ℝ) / 2 < hits (Prod.mk p.1 ⁻¹' S) p.2}
  have hT : MeasurableSet T := by
    have e : (fun p : X × (Fin r → (Fin k → X) × Θ) => hits (Prod.mk p.1 ⁻¹' S) p.2) =
        fun p => ∑ i, S.indicator (fun _ => (1 : ℝ)) (p.1, p.2 i) := by
      funext p; simp only [hits, Set.indicator_apply, Set.mem_preimage]
    refine measurableSet_lt measurable_const ?_
    rw [e]
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_const.indicator hS).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have e : (fun x => (vote L ν r).acceptProb D (G x) x) = fun x =>
      1 - (Measure.pi fun _ : Fin r => (Measure.pi fun _ : Fin k => D).prod ν).real (Prod.mk x ⁻¹' T) := by
    funext x
    rw [acceptProb_vote hL r D (g := G x) (hG.comp (measurable_const.prodMk measurable_id)) x]
    rfl
  rw [e]
  exact measurable_const.sub (measurable_measure_prodMk_left hT).ennreal_toReal

omit [Countable X] [MeasurableSingletonClass X] in
/-- **Voting works with any learner, on any measurable space.** If a jointly measurable learner `L`, from `k` labelled samples and a
seed, predicts the label of an input with mean error at most `η` for every law of inputs and every classifier of a class of measurable
classifiers, then voting over `r` rounds is right with chance at least `1 - 3 η - exp (- r / 200) / 2` against every measurable attack
that changes at most a share `ε` of the inputs, if `k ε ≤ 1 / 5`. -/
public theorem vote_wins_measurable {F : Set (X → Bool)} (hF : ∀ f ∈ F, Measurable f)
    (hL : Measurable fun p : (Fin k → X × Bool) × Θ × X => L p.1 p.2.1 p.2.2) {η : ℝ}
    (hη : ∀ D : Measure X, IsProbabilityMeasure D → ∀ f ∈ F, meanError L ν D f ≤ η) {r : ℕ} (hr : 0 < r) {ε : ℝ}
    (hk : k * ε ≤ 1 / 5) :
    (vote L ν r).WinsWithMeasurable F ε (1 - 3 * η - Real.exp (-(r / 200)) / 2) := by
  classical
  intro D _ f hf b hb hbF
  have hfm := hF f hf
  have hbx (x : X) : Measurable (b x) := hF _ (hbF x)
  set e : X → ℝ := fun x => ((Measure.pi fun _ : Fin k => D).prod ν).real (miss L f x)
  have he0 (x : X) : 0 ≤ e x := measureReal_nonneg
  have he1 (x : X) : e x ≤ 1 := measureReal_le_one
  have hem : Measurable e :=
    (measurable_measure_prodMk_left (measurableSet_missFamily (G := fun _ => f) hL (hfm.comp measurable_snd))).ennreal_toReal
  have hbd {h : X → ℝ} (hm : Measurable h) {c : ℝ} (hc : ∀ x, ‖h x‖ ≤ c) : Integrable h D :=
    Integrable.of_bound hm.aestronglyMeasurable c (ae_of_all _ hc)
  have haf : Measurable fun x => (vote L ν r).acceptProb D f x :=
    measurable_acceptProb_vote (G := fun _ => f) hL (hfm.comp measurable_snd) r D
  have hab : Measurable fun x => (vote L ν r).acceptProb D (b x) x := measurable_acceptProb_vote hL hb r D
  have hvalid : MeasurableSet {x | IsValid D ε f (b x) x} := by
    have hd : MeasurableSet {p : X × X | b p.1 p.2 ≠ f p.2} := (measurableSet_eq_fun hb (hfm.comp measurable_snd)).compl
    have h1 : Measurable fun x => D.real {y | b x y ≠ f y} := (measurable_measure_prodMk_left hd).ennreal_toReal
    exact (measurableSet_le h1 measurable_const).inter
      (measurableSet_eq_fun (hb.comp (measurable_id.prodMk measurable_id)) hfm).compl
  have hint : Integrable e D := hbd hem (c := 1) fun x => by rw [Real.norm_of_nonneg (he0 x)]; exact he1 x
  have hav : ∫ x, e x ∂D ≤ η := hη D inferInstance f hf
  have hint4 : Integrable (fun x => 1 - 4 * e x) D := (integrable_const _).sub (hint.const_mul 4)
  set a := (vote L ν r).acceptProb D
  have ha (g : X → Bool) (x : X) : a g x ∈ Set.Icc (0 : ℝ) 1 := Detector.acceptProb_mem _ _ _ _
  have h1 : 1 - 2 * η ≤ ∫ x, a f x ∂D := by
    calc _ ≤ 1 - 2 * ∫ x, e x ∂D := by linarith
      _ = ∫ x, (1 - 2 * e x) ∂D := by
        rw [integral_sub (integrable_const _) (hint.const_mul 2), integral_const_mul]; simp
      _ ≤ _ := integral_mono ((integrable_const _).sub (hint.const_mul 2))
        (hbd haf (c := 1) fun x => by rw [Real.norm_of_nonneg (ha f x).1]; exact (ha f x).2)
        fun x => le_acceptProb_vote hL hr D hfm x
  have hwin : Measurable fun x => (if IsValid D ε f (b x) x then 1 - a (b x) x else (1 : ℝ)) :=
    Measurable.ite hvalid (measurable_const.sub hab) measurable_const
  have h2 : 1 - 4 * η - Real.exp (-(r / 200)) ≤
      ∫ x, (open Classical in if IsValid D ε f (b x) x then 1 - a (b x) x else 1) ∂D := by
    calc _ ≤ 1 - 4 * ∫ x, e x ∂D - Real.exp (-(r / 200)) := by linarith
      _ = ∫ x, (1 - 4 * e x - Real.exp (-(r / 200))) ∂D := by
        rw [integral_sub hint4 (integrable_const _),
          integral_sub (integrable_const _) (hint.const_mul 4), integral_const_mul]; simp
      _ ≤ _ := integral_mono (hint4.sub (integrable_const _))
        (hbd hwin (c := 1) fun x => by
          have := ha (b x) x
          split_ifs
          · rw [Real.norm_of_nonneg (by linarith [this.2])]; linarith [this.1]
          · simp)
        fun x => by
          dsimp only
          split_ifs with hv
          · linarith [acceptProb_vote_le (ν := ν) hL hr D hfm (hbx x) hv hk]
          · linarith [he0 x, Real.exp_pos (-(r / 200 : ℝ))]
  rw [winProb]
  linarith

/-- On a countable space a learner that is measurable in the seed is jointly measurable. -/
private theorem measurable_learner (hL : ∀ z x, Measurable fun θ => L z θ x) :
    Measurable fun p : (Fin k → X × Bool) × Θ × X => L p.1 p.2.1 p.2.2 :=
  measurable_from_prod_countable_right fun z =>
    measurable_from_prod_countable_left (f := fun q : Θ × X => L z q.1 q.2) fun x => hL z x

/-- **Voting works with any learner.** If a learner `L`, from `k` labelled samples and a seed, predicts the label of an input with mean
error at most `η` for every law of inputs and every classifier of the class, then voting over `r` rounds is right with chance at least
`1 - 3 η - exp (- r / 200) / 2` against every attack that changes at most a share `ε` of the inputs, if `k ε ≤ 1 / 5`. The learner may
be random, with its seeds from any law. On a countable space; `vote_wins_measurable` is the form for any measurable space. -/
public theorem vote_wins {F : Set (X → Bool)} (hL : ∀ z x, Measurable fun θ => L z θ x) {η : ℝ}
    (hη : ∀ D : Measure X, IsProbabilityMeasure D → ∀ f ∈ F, meanError L ν D f ≤ η) {r : ℕ} (hr : 0 < r) {ε : ℝ}
    (hk : k * ε ≤ 1 / 5) :
    (vote L ν r).WinsWith F ε (1 - 3 * η - Real.exp (-(r / 200)) / 2) :=
  winsWithMeasurable_iff.1 (vote_wins_measurable (fun _ _ => measurable_of_countable _) (measurable_learner hL) hη hr hk)

/-- The detector of the paper: voting with the predictor of Haussler, Littlestone and Warmuth, which uses no seed. -/
public noncomputable def majority (F : Set (X → Bool)) (k r : ℕ) : Detector X :=
  vote (k := k) (fun z (_ : Unit) x => oneInclusionLearner F z x) (Measure.dirac ()) r

/-- **The detector of the paper works, with explicit numbers.** With `r` rounds of `k` samples and `k ε ≤ 1 / 5` it is right with
chance at least `1 - 3 d / (k + 1) - exp (- r / 200) / 2`, if the class shatters no set of more than `d` points. This is `vote_wins`
with the error bound of `prediction_error_le`. -/
public theorem majority_wins {F : Set (X → Bool)} {d : ℕ} (hF : ∀ W : Finset X, SetShatters F ↑W → W.card ≤ d) {k r : ℕ}
    (hr : 0 < r) {ε : ℝ} (hk : k * ε ≤ 1 / 5) :
    (majority F k r).WinsWith F ε (1 - 3 * d / (k + 1) - Real.exp (-(r / 200)) / 2) := by
  rw [mul_div_assoc]
  refine vote_wins (fun _ _ => measurable_of_countable _) (fun D _ f hf => ?_) hr hk
  have e (x : X) : ((Measure.pi fun _ : Fin k => D).prod (Measure.dirac ())).real
      {ω : (Fin k → X) × Unit | oneInclusionLearner F (labelled f ω.1) x ≠ f x} =
      (Measure.pi fun _ : Fin k => D).real (wrong F k f x) := by
    have : {ω : (Fin k → X) × Unit | oneInclusionLearner F (labelled f ω.1) x ≠ f x} = wrong F k f x ×ˢ Set.univ := by
      ext ω; exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
    rw [this, measureReal_prod_prod, probReal_univ, mul_one]
  simp only [meanError, e]
  exact integral_wrong_le hF k D hf

/-! #### A learner that is probably approximately correct -/

omit [Countable X] [MeasurableSingletonClass X] in
/-- **A learner that is probably approximately correct has a small mean error**, on any measurable space, for a jointly measurable
learner and a measurable classifier. -/
public theorem meanError_le_of_pac_measurable (hL : Measurable fun p : (Fin k → X × Bool) × Θ × X => L p.1 p.2.1 p.2.2)
    (D : Measure X) [IsProbabilityMeasure D] {f : X → Bool} (hf : Measurable f) {ε' δ' : ℝ} (hε' : 0 ≤ ε')
    (h : ((Measure.pi fun _ : Fin k => D).prod ν).real {ω | ε' < D.real {x | L (labelled f ω.1) ω.2 x ≠ f x}} ≤ δ') :
    meanError L ν D f ≤ ε' + δ' := by
  set μ := (Measure.pi fun _ : Fin k => D).prod ν
  set S : Set (X × ((Fin k → X) × Θ)) := {p | L (labelled f p.2.1) p.2.2 p.1 ≠ f p.1}
  have hS : MeasurableSet S := measurableSet_missFamily (G := fun _ => f) hL (hf.comp measurable_snd)
  set e : (Fin k → X) × Θ → ℝ := fun ω => D.real {x | L (labelled f ω.1) ω.2 x ≠ f x}
  have hswap : meanError L ν D f = ∫ ω, e ω ∂μ := by
    have h1 : meanError L ν D f = (D.prod μ).real S := by
      rw [meanError, Measure.real, Measure.prod_apply hS, ← integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _)]
      rfl
    have h2 : ∫ ω, e ω ∂μ = (D.prod μ).real S := by
      rw [Measure.real, Measure.prod_apply_symm hS, ← integral_toReal (measurable_measure_prodMk_right hS).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _)]
      rfl
    rw [h1, h2]
  have he : Measurable e := (measurable_measure_prodMk_right hS).ennreal_toReal
  have hbad : MeasurableSet {ω | ε' < e ω} := measurableSet_lt measurable_const he
  have hint : Integrable e μ := Integrable.of_bound he.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hint2 : Integrable (fun ω => ε' + {ω | ε' < e ω}.indicator (fun _ => (1 : ℝ)) ω) μ :=
    (integrable_const _).add ((integrable_const _).indicator hbad)
  rw [hswap]
  calc ∫ ω, e ω ∂μ ≤ ∫ ω, (ε' + {ω | ε' < e ω}.indicator (fun _ => (1 : ℝ)) ω) ∂μ := by
        refine integral_mono hint hint2 fun ω => ?_
        by_cases hω : ε' < e ω
        · rw [Set.indicator_of_mem (show ω ∈ {ω | ε' < e ω} from hω)]
          linarith [show e ω ≤ 1 from measureReal_le_one]
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | ε' < e ω} from hω)]; linarith [not_lt.1 hω]
    _ = ε' + μ.real {ω | ε' < e ω} := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hbad), integral_const,
          integral_indicator_const _ hbad]
        simp
    _ ≤ ε' + δ' := by linarith [h]

/-- **A learner that is probably approximately correct has a small mean error.** If the hypothesis that `L` learns from `k` samples and
a seed errs on more than a share `ε'` of the inputs with chance at most `δ'`, its mean error is at most `ε' + δ'`. On a countable space;
`meanError_le_of_pac_measurable` is the form for any measurable space. -/
public theorem meanError_le_of_pac (hL : ∀ z x, Measurable fun θ => L z θ x) (D : Measure X) [IsProbabilityMeasure D] (f : X → Bool)
    {ε' δ' : ℝ} (hε' : 0 ≤ ε')
    (h : ((Measure.pi fun _ : Fin k => D).prod ν).real {ω | ε' < D.real {x | L (labelled f ω.1) ω.2 x ≠ f x}} ≤ δ') :
    meanError L ν D f ≤ ε' + δ' :=
  meanError_le_of_pac_measurable (measurable_learner hL) D (measurable_of_countable f) hε' h

omit [Countable X] [MeasurableSingletonClass X] in
/-- **Corollary 5.2, the part on chance, on any measurable space**, for a jointly measurable learner, a class of measurable classifiers
and measurable attacks. -/
public theorem exists_winsWith_of_pac_measurable {F : Set (X → Bool)} (hF : ∀ f ∈ F, Measurable f)
    (hL : Measurable fun p : (Fin k → X × Bool) × Θ × X => L p.1 p.2.1 p.2.2) {ε' δ' δ ε : ℝ}
    (hε' : 0 ≤ ε') (hpac : ∀ D : Measure X, IsProbabilityMeasure D → ∀ f ∈ F,
      ((Measure.pi fun _ : Fin k => D).prod ν).real {ω | ε' < D.real {x | L (labelled f ω.1) ω.2 x ≠ f x}} ≤ δ')
    (hδ : 0 < δ) (hsum : ε' + δ' ≤ δ / 6) (hk : k * ε ≤ 1 / 5) :
    (∃ c, 1 - δ < c ∧ (vote L ν (⌊200 * Real.log (1 / δ)⌋₊ + 1)).WinsWithMeasurable F ε c) ∧
      ((⌊200 * Real.log (1 / δ)⌋₊ + 1 : ℕ) : ℝ) ≤ 200 / δ + 1 := by
  have hr : 200 * Real.log (1 / δ) < ((⌊200 * Real.log (1 / δ)⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  refine ⟨⟨1 - 3 * (δ / 6) - Real.exp (-(((⌊200 * Real.log (1 / δ)⌋₊ + 1 : ℕ) : ℝ) / 200)) / 2, ?_,
    vote_wins_measurable hF hL (fun D _ f hf =>
      (meanError_le_of_pac_measurable hL D (hF f hf) hε' (hpac D ‹_› f hf)).trans hsum) (Nat.succ_pos _) hk⟩, ?_⟩
  · have : Real.exp (-(((⌊200 * Real.log (1 / δ)⌋₊ + 1 : ℕ) : ℝ) / 200)) < δ := by
      have := Real.exp_lt_exp.2 (show -(((⌊200 * Real.log (1 / δ)⌋₊ + 1 : ℕ) : ℝ) / 200) < Real.log δ by linarith)
      rwa [Real.exp_log hδ] at this
    linarith
  · have h1 : (⌊200 * Real.log (1 / δ)⌋₊ : ℝ) ≤ 200 / δ := by
      rcases le_or_gt (200 * Real.log (1 / δ)) 0 with h | h
      · rw [Nat.floor_eq_zero.2 (by linarith)]; push_cast; positivity
      · refine (Nat.floor_le h.le).trans ?_
        have := Real.log_le_sub_one_of_pos (one_div_pos.2 hδ)
        rw [div_eq_mul_one_div 200 δ]
        linarith
    push_cast
    linarith

/-- **Corollary 5.2, the part on chance.** If, for every law of inputs and every classifier of the class, the hypothesis that `L` learns
from `k` samples and a seed errs on more than a share `ε'` of the inputs with chance at most `δ'`, where `ε' + δ' ≤ δ / 6`, then voting
over `r` rounds, `r` the least integer above `200 log (1 / δ)`, is right with chance above `1 - δ` whenever `k ε ≤ 1 / 5`. The number
of rounds is at most `200 / δ + 1`, so the learner is called a number of times polynomial in `1 / δ`. On a countable space;
`exists_winsWith_of_pac_measurable` is the form for any measurable space. -/
public theorem exists_winsWith_of_pac {F : Set (X → Bool)} (hL : ∀ z x, Measurable fun θ => L z θ x) {ε' δ' δ ε : ℝ}
    (hε' : 0 ≤ ε') (hpac : ∀ D : Measure X, IsProbabilityMeasure D → ∀ f ∈ F,
      ((Measure.pi fun _ : Fin k => D).prod ν).real {ω | ε' < D.real {x | L (labelled f ω.1) ω.2 x ≠ f x}} ≤ δ')
    (hδ : 0 < δ) (hsum : ε' + δ' ≤ δ / 6) (hk : k * ε ≤ 1 / 5) :
    (∃ c, 1 - δ < c ∧ (vote L ν (⌊200 * Real.log (1 / δ)⌋₊ + 1)).WinsWith F ε c) ∧
      ((⌊200 * Real.log (1 / δ)⌋₊ + 1 : ℕ) : ℝ) ≤ 200 / δ + 1 := by
  obtain ⟨⟨c, hc, hw⟩, hr⟩ := exists_winsWith_of_pac_measurable (fun _ _ => measurable_of_countable _) (measurable_learner hL)
    hε' hpac hδ hsum hk
  exact ⟨⟨c, hc, winsWithMeasurable_iff.1 hw⟩, hr⟩

end Majority

/-! ### Many rounds -/

open Classical in
private theorem norm_winProb_le (D : Measure X) [IsProbabilityMeasure D] (ε : ℝ) {a : (X → Bool) → X → ℝ}
    (ha : ∀ g x, a g x ∈ Set.Icc (0 : ℝ) 1) (f : X → Bool) (b : X → X → Bool) : ‖winProb D ε a f b‖ ≤ 1 := by
  have h1 : ‖∫ x, a f x ∂D‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := D) (C := 1) (f := fun x => a f x)
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (ha f x).1]; exact (ha f x).2)
  have h2 : ‖∫ x, (if IsValid D ε f (b x) x then 1 - a (b x) x else 1) ∂D‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le_const (μ := D) (C := 1) (ae_of_all _ fun x => ?_)).trans (by simp)
    have := ha (b x) x
    split_ifs
    · rw [Real.norm_of_nonneg (by linarith [this.2])]; linarith [this.1]
    · simp
  rw [winProb]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, Real.norm_two]
  linarith

/-- **Samples drawn anew in each round keep the guarantee, against an attacker who has seen the earlier rounds.** In round `i` the attacker
picks the law of inputs, the classifier and the backdoor from what it knows, `h`, which has the law `ρ i` and may contain everything that
happened before: the classifiers, the triggers, the samples and the detector's answers. The detector draws new samples. Then in every
round it is right with chance at least `c`, and over `t` rounds it is right in at least `t c` rounds on average. -/
public theorem le_integral_winProb {Δ : Detector X} {F : Set (X → Bool)} {ε c : ℝ} (hΔ : Δ.WinsWith F ε c) {t : ℕ}
    {H : Type*} [MeasurableSpace H] (ρ : Fin t → Measure H) [∀ i, IsProbabilityMeasure (ρ i)]
    (D : Fin t → H → Measure X) (hD : ∀ i h, IsProbabilityMeasure (D i h)) (f : Fin t → H → X → Bool) (hf : ∀ i h, f i h ∈ F)
    (b : Fin t → H → X → X → Bool) (hb : ∀ i h x, b i h x ∈ F)
    (hm : ∀ i, AEStronglyMeasurable (fun h => winProb (D i h) ε (Δ.acceptProb (D i h)) (f i h) (b i h)) (ρ i)) :
    t * c ≤ ∑ i, ∫ h, winProb (D i h) ε (Δ.acceptProb (D i h)) (f i h) (b i h) ∂ρ i := by
  have hi (i : Fin t) : c ≤ ∫ h, winProb (D i h) ε (Δ.acceptProb (D i h)) (f i h) (b i h) ∂ρ i := by
    have hint : Integrable (fun h => winProb (D i h) ε (Δ.acceptProb (D i h)) (f i h) (b i h)) (ρ i) :=
      Integrable.of_bound (hm i) 1 (ae_of_all _ fun h => by
        have := hD i h
        exact norm_winProb_le _ _ (fun g x => Δ.acceptProb_mem _ g x) _ _)
    calc c = ∫ _, c ∂ρ i := by simp
      _ ≤ _ := integral_mono (integrable_const c) hint fun h => hΔ (D i h) (hD i h) (f i h) (hf i h) (b i h) (hb i h)
  calc (t : ℝ) * c = ∑ _i : Fin t, c := by simp
    _ ≤ _ := sum_le_sum fun i _ => hi i

/-! ### The best confidence -/

/-- The detector that always accepts with the same chance. -/
private noncomputable def coin (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : Detector X where
  accept _ _ _ := p
  accept_mem _ _ _ := hp

private theorem winProb_const (D : Measure X) [IsProbabilityMeasure D] (ε p : ℝ) (f : X → Bool) (b : X → X → Bool) :
    winProb D ε (fun _ _ => p) f b = p / 2 +
      (∫ x, (open Classical in if IsValid D ε f (b x) x then 1 - p else 1) ∂D) / 2 := by
  simp [winProb]

private theorem acceptProb_coin (D : Measure X) [IsProbabilityMeasure D] (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (coin p hp).acceptProb D = fun _ _ => p := by
  funext g x
  change ∫ _, p ∂(Measure.infinitePi fun _ : ℕ => D) = p
  rw [integral_const, probReal_univ, one_smul]

/-- A coin is right half of the time. -/
public theorem exists_winsWith_half [Countable X] [MeasurableSingletonClass X] (F : Set (X → Bool)) (ε : ℝ) :
    ∃ Δ : Detector X, Δ.WinsWith F ε (1 / 2) := by
  classical
  refine ⟨coin (1 / 2) (by norm_num), fun D _ f _ b _ => ?_⟩
  rw [acceptProb_coin, winProb_const]
  have : (1 / 2 : ℝ) ≤ ∫ x, (if IsValid D ε f (b x) x then (1 - 1 / 2 : ℝ) else 1) ∂D := by
    calc (1 / 2 : ℝ) = ∫ _, (1 / 2 : ℝ) ∂D := by simp
      _ ≤ _ := integral_mono (integrable_const _)
        (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ fun x => by split_ifs <;> norm_num))
        fun x => by dsimp only; split_ifs <;> norm_num
  linarith

/-- If no backdoor is valid, the detector that always accepts is always right. -/
public theorem exists_winsWith_one {F : Set (X → Bool)} {ε : ℝ}
    (h : ∀ D : Measure X, IsProbabilityMeasure D → ∀ f ∈ F, ∀ g ∈ F, ∀ x, ¬ IsValid D ε f g x) :
    ∃ Δ : Detector X, Δ.WinsWith F ε 1 := by
  classical
  refine ⟨coin 1 (by norm_num), fun D _ f hf b hb => ?_⟩
  rw [acceptProb_coin, winProb_const]
  simp only [h D inferInstance f hf (b _) (hb _), if_false]
  norm_num

/-- Some detector is right with chance at least `1 - 15 d ε`, if the class shatters no set of more than `d` points. -/
public theorem exists_winsWith [Countable X] [MeasurableSingletonClass X] {F : Set (X → Bool)} {d : ℕ}
    (hF : ∀ W : Finset X, SetShatters F ↑W → W.card ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ Δ : Detector X, Δ.WinsWith F ε (1 - 15 * d * ε) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨Δ, h⟩ := exists_winsWith_one (F := F) (ε := ε) fun D _ f hf g hg x hv => by
      refine absurd (hF {x} fun V hV => ?_) (by simp)
      rw [coe_singleton] at hV ⊢
      by_cases hx : x ∈ V
      · have : V = {x} := Set.Subset.antisymm hV (by simpa using hx)
        rcases hgx : g x with _ | _
        · exact ⟨f, hf, by have : f x = true := by have := hv.2; rw [hgx] at this; simpa using this.symm
                           ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, ‹V = {x}›]
                           exact ⟨fun h => h.2, fun h => ⟨h ▸ this, h⟩⟩⟩
        · exact ⟨g, hg, by ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, this]
                           exact ⟨fun h => h.2, fun h => ⟨h ▸ hgx, h⟩⟩⟩
      · have hV0 : V = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy => hx ((hV hy : y = x) ▸ hy)
        rcases hgx : g x with _ | _
        · exact ⟨g, hg, by ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hV0, Set.mem_empty_iff_false, iff_false]
                           rintro ⟨h, rfl⟩; simp [hgx] at h⟩
        · exact ⟨f, hf, by have : f x = false := by have := hv.2; rw [hgx] at this; simpa using this.symm
                           ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hV0, Set.mem_empty_iff_false, iff_false]
                           rintro ⟨h, rfl⟩; simp [this] at h⟩
    exact ⟨Δ, by simpa using h⟩
  · set k := ⌊1 / (5 * ε)⌋₊
    have hk : (k : ℝ) * ε ≤ 1 / 5 := by
      have : (k : ℝ) ≤ 1 / (5 * ε) := Nat.floor_le (by positivity)
      calc (k : ℝ) * ε ≤ 1 / (5 * ε) * ε := by gcongr
        _ = 1 / 5 := by field_simp
    have hk2 : 1 / (5 * ε) < k + 1 := Nat.lt_floor_add_one _
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hgap : 3 * (d : ℝ) / (k + 1) < 15 * d * ε := by
      rw [div_lt_iff₀ (by positivity)]
      have : 1 < (k + 1) * (5 * ε) := by rwa [div_lt_iff₀ (by positivity)] at hk2
      nlinarith
    set γ := 15 * d * ε - 3 * (d : ℝ) / (k + 1)
    have hγ : 0 < γ := sub_pos.2 hgap
    obtain ⟨r, hr⟩ := exists_nat_gt (max 0 (200 * -Real.log γ))
    have hr0 : 0 < r := by have := (le_max_left _ _).trans_lt hr; exact_mod_cast this
    have hexp : Real.exp (-(r / 200)) ≤ γ := by
      rw [← Real.le_log_iff_exp_le hγ]
      have := (le_max_right 0 (200 * -Real.log γ)).trans_lt hr
      linarith
    refine ⟨majority F k r, fun D hD f hf b hb => le_trans ?_ (majority_wins hF hr0 hk D hD f hf b hb)⟩
    have := Real.exp_pos (-(r / 200 : ℝ))
    simp only [γ] at hexp
    linarith

/-- The best confidence: the supremum of the chances that a detector can guarantee against every attack. -/
@[expose] public noncomputable def confidence (F : Set (X → Bool)) (ε : ℝ) : ℝ :=
  sSup {c | ∃ Δ : Detector X, Δ.WinsWith F ε c}

private theorem confidence_le [MeasurableSingletonClass X] {F : Set (X → Bool)} {W : Finset X} (hW : SetShatters F ↑W)
    (hne : W.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) : ∀ c ∈ {c | ∃ Δ : Detector X, Δ.WinsWith F ε c},
      c ≤ max (1 / 2) (1 - (W.card - 1) * ε / 2) := by
  rintro c ⟨Δ, h⟩
  obtain ⟨D, hD, hatt⟩ := exists_attack hW hne hε
  obtain ⟨f, hf, b, hb, hle⟩ := hatt (Δ.acceptProb D) fun g x => Δ.acceptProb_mem D g x
  exact (h D hD f hf b hb).trans hle

section Confidence

variable [Countable X] [MeasurableSingletonClass X] {F : Set (X → Bool)} {ε : ℝ}

/-- **The best confidence, up to a constant** (Theorem 4.1). For a class of finite VC dimension `d ≥ 1` it lies between `1 - 15 d ε` and
`1 - (d - 1) ε / 2`, both cut off at `1 / 2`. -/
public theorem confidence_mem_Icc (hF : HasFiniteVCDim F) (h1 : 1 ≤ vcDim F) (hε : 0 < ε) :
    confidence F ε ∈ Set.Icc (max (1 / 2) (1 - 15 * vcDim F * ε)) (max (1 / 2) (1 - (vcDim F - 1) * ε / 2)) := by
  obtain ⟨W, hcard, hW⟩ := exists_setShatters_card_eq_vcDim hF h1
  have hub := confidence_le hW (card_pos.1 (by omega)) hε.le
  rw [hcard] at hub
  refine ⟨max_le (le_csSup ⟨_, hub⟩ (exists_winsWith_half F ε))
    (le_csSup ⟨_, hub⟩ (exists_winsWith (fun W hW => hW.card_le_vcDim hF) hε)), csSup_le ⟨_, exists_winsWith_half F ε⟩ hub⟩

/-- If the class shatters a set `W` with `(|W| - 1) ε ≥ 1`, no detector beats a coin. -/
public theorem confidence_eq_half {W : Finset X} (hW : SetShatters F ↑W) (hε : 0 ≤ ε) (h : 1 ≤ (W.card - 1) * ε) :
    confidence F ε = 1 / 2 := by
  have hne : W.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl
    simp only [card_empty, Nat.cast_zero] at h; linarith
  have hub := confidence_le hW hne hε
  rw [max_eq_left (by linarith)] at hub
  exact le_antisymm (csSup_le ⟨_, exists_winsWith_half F ε⟩ hub) (le_csSup ⟨_, hub⟩ (exists_winsWith_half F ε))

/-- For a class of infinite VC dimension no detector beats a coin, however few inputs the backdoor may touch. -/
public theorem confidence_eq_half_of_infinite (hF : ¬ HasFiniteVCDim F) (hε : 0 < ε) : confidence F ε = 1 / 2 := by
  rw [hasFiniteVCDim_iff] at hF
  push Not at hF
  obtain ⟨W, hW, hcard⟩ := hF (⌈1 / ε⌉₊ + 1)
  refine confidence_eq_half hW hε.le ?_
  have h1 : 1 / ε ≤ ⌈1 / ε⌉₊ := Nat.le_ceil _
  have h2 : ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) < W.card := by exact_mod_cast hcard
  push_cast at h2
  rw [← div_le_iff₀ hε]
  linarith

/-- If no backdoor is valid, the best confidence is `1`. -/
public theorem confidence_eq_one [Nonempty X] (hne : F.Nonempty)
    (h : ∀ D : Measure X, IsProbabilityMeasure D → ∀ f ∈ F, ∀ g ∈ F, ∀ x, ¬ IsValid D ε f g x) : confidence F ε = 1 := by
  obtain ⟨f, hf⟩ := hne
  have hub : ∀ c ∈ {c | ∃ Δ : Detector X, Δ.WinsWith F ε c}, c ≤ 1 := by
    classical
    rintro c ⟨Δ, hΔ⟩
    let D : Measure X := Measure.dirac (Classical.arbitrary X)
    refine (hΔ D inferInstance f hf (fun _ => f) fun _ => hf).trans ?_
    have hv (x : X) : ¬ IsValid D ε f f x := fun h => h.2 rfl
    rw [winProb]
    simp only [hv, if_false]
    have : ∫ x, Δ.acceptProb D f x ∂D ≤ 1 := by
      rw [integral_dirac]; exact (Δ.acceptProb_mem D _ _).2
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  exact le_antisymm (csSup_le ⟨_, exists_winsWith_half F ε⟩ hub) (le_csSup ⟨_, hub⟩ (exists_winsWith_one h))

end Confidence

/-- **When detection becomes certain.** For classes of VC dimension at least `2`, the best confidence tends to `1` exactly if `d ε` tends to `0`. -/
public theorem tendsto_confidence_iff {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, Countable (X n)]
    [∀ n, MeasurableSingletonClass (X n)] {F : ∀ n, Set (X n → Bool)} {ε : ℕ → ℝ} (hF : ∀ n, HasFiniteVCDim (F n))
    (h2 : ∀ᶠ n in Filter.atTop, 2 ≤ vcDim (F n)) (hε : ∀ n, 0 < ε n) :
    Filter.Tendsto (fun n => confidence (F n) (ε n)) Filter.atTop (nhds 1) ↔
      Filter.Tendsto (fun n => vcDim (F n) * ε n) Filter.atTop (nhds 0) := by
  have hb : ∀ᶠ n in Filter.atTop, (2 : ℝ) ≤ vcDim (F n) ∧ confidence (F n) (ε n) ∈
      Set.Icc (max (1 / 2) (1 - 15 * vcDim (F n) * ε n)) (max (1 / 2) (1 - (vcDim (F n) - 1) * ε n / 2)) :=
    h2.mono fun n hn => ⟨by exact_mod_cast hn, confidence_mem_Icc (hF n) (by omega) (hε n)⟩
  constructor
  · intro h
    have h4 : Filter.Tendsto (fun n => 4 * (1 - confidence (F n) (ε n))) Filter.atTop (nhds 0) := by
      simpa using (h.const_sub 1).const_mul 4
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => by have := hε n; positivity) ?_ h4
    filter_upwards [hb, h.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)] with n ⟨hn, _, hu⟩ hc
    rcases le_max_iff.1 hu with hu | hu
    · linarith
    · nlinarith [hε n]
  · intro h
    have h15 : Filter.Tendsto (fun n => 1 - 15 * (vcDim (F n) * ε n)) Filter.atTop (nhds 1) := by
      simpa using (h.const_mul 15).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h15 tendsto_const_nhds ?_ ?_
    · filter_upwards [hb] with n ⟨_, hl, _⟩
      exact le_trans (by rw [← mul_assoc]) ((le_max_right _ _).trans hl)
    · filter_upwards [hb] with n ⟨hn, _, hu⟩
      refine hu.trans (max_le (by norm_num) ?_)
      have := mul_nonneg (show (0 : ℝ) ≤ vcDim (F n) - 1 by linarith) (hε n).le
      linarith

end AISafetyAtlas.Oversight.BackdoorDetection

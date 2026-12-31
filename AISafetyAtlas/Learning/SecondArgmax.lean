module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# A trained network with a proved error rate

AlgZoo is a collection of very small trained networks from the Alignment Research Center, made as tests for interpretability. The smallest of the networks that name the position of the second largest number reads two numbers, and has ten weights. Here
its error rate for two independent standard normal numbers is computed exactly from the stored weights.

* `trained_not_isRight_iff` -- **where the network is wrong**: between the line `x 1 = x 0` and a line next to it, on both sides of the origin.
* `errorRate_trained` -- **the error rate is `(arctan slopeLeft - arctan slopeRight) / (2 π)`**, with two fractions that come from the weights.
* `errorRate_trained_mem` -- this is between `1 / 12915` and `1 / 12914`.
* `errorRate_handmade` -- a network of the same shape with the weights `1` and `-1` is always right.
* `normalPair_cone`, `normalPair_wedge` -- two independent standard normal numbers fall into a cone with the share that its angle has of the full angle.

## Why it holds

The network has no biases and cuts off negative values, so its answer depends only on the direction of `(x 0, x 1)`. On each side of the origin the score difference is linear on a few pieces, and it changes its sign at one line, close to `x 1 = x 0`. The
direction of two normal numbers is even, so the error rate is the angle between the lines.

## Scope

* The weights are the 32-bit numbers in the file, as exact fractions. The network is computed here with real numbers. A run in 32-bit arithmetic rounds and may differ for inputs very close to the lines.
* This way of going through all pieces does not scale: their number grows quickly with the length of the input.
* Nothing is said about how the network was trained.

## Provenance

The network is "zoo_2nd_argmax(2, 2)" of AlgZoo. The explanation by pieces, the estimate of about one error in 13,000 and the network with simple weights are from the post "AlgZoo: uninterpreted models with fewer than 1,500 parameters" (Alignment Research Center, 2026).
The exact rate and the proof are written out here. See `docs/provenance/second-argmax.md`.
-/

namespace AISafetyAtlas.Learning.SecondArgmax

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

/-! ### Two normal numbers have an even direction -/

/-- Two independent standard normal numbers. -/
@[expose] public noncomputable def normalPair : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

private theorem normalPair_eq : normalPair = (volume : Measure (ℝ × ℝ)).withDensity fun p => ENNReal.ofReal ((2 * π)⁻¹ * exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by
  rw [normalPair, gaussianReal_of_var_ne_zero _ one_ne_zero, prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), ← Measure.volume_eq_prod]
  congr 1; funext p
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
  congr 1
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_mul_mul_comm, ← mul_inv, mul_self_sqrt (by positivity), ← exp_add]
  congr 2; ring

private theorem cone_aux {W : Set (ℝ × ℝ)} (hW : MeasurableSet W) {Θ : Set ℝ} (hΘ : MeasurableSet Θ) (h : ∀ r > 0, ∀ θ ∈ Ioo (-π) π, (r * cos θ, r * sin θ) ∈ W ↔ θ ∈ Θ) :
    normalPair W = (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * ((2 * π)⁻¹ * exp (-r ^ 2 / 2)))) * volume (Θ ∩ Ioo (-π) π) := by
  rw [normalPair_eq, withDensity_apply _ hW, ← lintegral_indicator hW, ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have e : ∀ᵐ p ∂((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict (Ioo (-π) π)), ENNReal.ofReal p.1 • W.indicator (fun p => ENNReal.ofReal ((2 * π)⁻¹ * exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))) (polarCoord.symm p) =
      ENNReal.ofReal (p.1 * ((2 * π)⁻¹ * exp (-p.1 ^ 2 / 2))) * Θ.indicator 1 p.2 := by
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).2 (.of_forall fun p hp => ?_)
    obtain ⟨r, θ⟩ := p
    have hr : 0 < r := hp.1
    have m := h r hr θ hp.2
    simp only [polarCoord_symm_apply, smul_eq_mul]
    by_cases c : θ ∈ Θ
    · rw [indicator_of_mem (m.2 c), indicator_of_mem c, Pi.one_apply, mul_one, ← ENNReal.ofReal_mul hr.le]
      congr 5
      nlinarith [sin_sq_add_cos_sq θ]
    · rw [indicator_of_notMem (fun k => c (m.1 k)), indicator_of_notMem c, mul_zero, mul_zero]
  rw [lintegral_congr_ae e, lintegral_prod_mul (f := fun r => ENNReal.ofReal (r * ((2 * π)⁻¹ * exp (-r ^ 2 / 2)))) (g := Θ.indicator 1) (by fun_prop) (measurable_one.indicator hΘ).aemeasurable, lintegral_indicator_one hΘ, Measure.restrict_apply hΘ]

/-- **A cone gets its share of the full angle.** The set `W` holds the points whose angle is in `Θ`. -/
public theorem normalPair_cone {W : Set (ℝ × ℝ)} (hW : MeasurableSet W) {Θ : Set ℝ} (hΘ : MeasurableSet Θ) (sub : Θ ⊆ Ioo (-π) π) (h : ∀ r > 0, ∀ θ ∈ Ioo (-π) π, (r * cos θ, r * sin θ) ∈ W ↔ θ ∈ Θ) :
    normalPair.real W = volume.real Θ / (2 * π) := by
  have all := cone_aux (W := univ) .univ (Θ := univ) .univ (by simp)
  have : IsProbabilityMeasure normalPair := by unfold normalPair; infer_instance
  rw [measure_univ, univ_inter, volume_Ioo, show π - -π = 2 * π by ring] at all
  have two : ENNReal.ofReal (2 * π) ≠ 0 := by simp [pi_pos]
  have k := (ENNReal.eq_div_iff two ENNReal.ofReal_ne_top).2 ((mul_comm _ _).trans all.symm)
  rw [measureReal_def, cone_aux hW hΘ h, inter_eq_left.2 sub, k, ENNReal.toReal_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
  ring

/-- **The chance of a wedge.** The point `(x, y)` lies to the right, between two lines through the origin. -/
public theorem normalPair_wedge {a b : ℝ} (h : a ≤ b) : normalPair.real {p | 0 < p.1 ∧ a * p.1 ≤ p.2 ∧ p.2 ≤ b * p.1} = (arctan b - arctan a) / (2 * π) := by
  have la := neg_pi_div_two_lt_arctan a
  have lb := arctan_lt_pi_div_two b
  rw [normalPair_cone (Θ := Icc (arctan a) (arctan b)) ?_ measurableSet_Icc (fun θ hθ => ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩) fun r hr θ hθ => ?_,
    volume_real_Icc_of_le (arctan_mono h)]
  · exact (measurableSet_lt measurable_const measurable_fst).inter ((measurableSet_le (by fun_prop) measurable_snd).inter (measurableSet_le measurable_snd (by fun_prop)))
  · simp only [mem_ofPred_eq, mem_Icc]
    by_cases c : θ ∈ Ioo (-(π / 2)) (π / 2)
    · have co := cos_pos_of_mem_Ioo c
      have t : sin θ = tan θ * cos θ := (tan_mul_cos co.ne').symm
      rw [← arctan_tan c.1 c.2, arctan_le_arctan_iff, arctan_le_arctan_iff, arctan_tan c.1 c.2, t]
      have rc := mul_pos hr co
      rw [show a * (r * cos θ) ≤ r * (tan θ * cos θ) ↔ a ≤ tan θ by rw [show r * (tan θ * cos θ) = tan θ * (r * cos θ) by ring]; exact mul_le_mul_iff_left₀ rc,
        show r * (tan θ * cos θ) ≤ b * (r * cos θ) ↔ tan θ ≤ b by rw [show r * (tan θ * cos θ) = tan θ * (r * cos θ) by ring]; exact mul_le_mul_iff_left₀ rc]
      exact ⟨fun k => k.2, fun k => ⟨rc, k⟩⟩
    · constructor
      · intro k
        have co : 0 < cos θ := pos_of_mul_pos_right k.1 hr.le
        refine absurd ?_ c
        constructor
        · by_contra l
          have : cos (-θ) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hθ.1, pi_pos])
          rw [cos_neg] at this; linarith
        · by_contra l
          linarith [cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 l) (by linarith [hθ.2, pi_pos])]
      · intro k; exact absurd ⟨by linarith [k.1], by linarith [k.2]⟩ c

/-- The same to the left of the origin. -/
public theorem normalPair_wedge_left {a b : ℝ} (h : a ≤ b) : normalPair.real {p | p.1 < 0 ∧ b * p.1 ≤ p.2 ∧ p.2 ≤ a * p.1} = (arctan b - arctan a) / (2 * π) := by
  have neg : normalPair.map (Prod.map Neg.neg Neg.neg) = normalPair := by
    rw [normalPair, ← Measure.map_prod_map _ _ measurable_neg measurable_neg]
    have : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    rw [this]
  have m : MeasurableSet {p : ℝ × ℝ | p.1 < 0 ∧ b * p.1 ≤ p.2 ∧ p.2 ≤ a * p.1} :=
    (measurableSet_lt measurable_fst measurable_const).inter ((measurableSet_le (by fun_prop) measurable_snd).inter (measurableSet_le measurable_snd (by fun_prop)))
  rw [← normalPair_wedge h]
  nth_rw 1 [← neg]
  rw [measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) m]
  congr 2; ext p
  simp only [mem_preimage, mem_ofPred_eq, Prod.map_fst, Prod.map_snd]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-! ### The network -/

/-- A recurrent network without biases. It reads one number after another. -/
public structure Net (h n : ℕ) where
  /-- From the number that is read to the hidden state. -/
  read : Fin h → ℝ
  /-- From the hidden state to the next one. -/
  step : Matrix (Fin h) (Fin h) ℝ
  /-- From the last hidden state to one score for each position. -/
  out : Matrix (Fin n) (Fin h) ℝ

variable {h n : ℕ}

/-- The hidden state after the numbers of the list. Negative values are cut off. -/
@[expose] public def Net.hidden (N : Net h n) (x : List ℝ) : Fin h → ℝ := x.foldl (fun s a i => max 0 (N.read i * a + ∑ j, N.step i j * s j)) 0

/-- The scores of the positions. -/
@[expose] public def Net.score (N : Net h n) (x : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, N.out i j * N.hidden (List.ofFn x) j

/-- The network is right on `x`: its highest score is at the position of the second largest number, and no other score is as high. -/
@[expose] public def Net.IsRight (N : Net h n) (x : Fin n → ℝ) : Prop := ∃ i, (∀ j ≠ i, N.score x j < N.score x i) ∧ (∃ j, x i < x j ∧ ∀ l ≠ j, l ≠ i → x l < x i)

/-- How often the network is wrong, for independent standard normal numbers. -/
@[expose] public noncomputable def Net.errorRate (N : Net h n) : ℝ := (Measure.pi fun _ : Fin n => gaussianReal 0 1).real {x | ¬ N.IsRight x}

/-- The network "zoo_2nd_argmax(2, 2)" of AlgZoo, with its ten weights as they are stored. -/
@[expose] public noncomputable def trained : Net 2 2 where
  read := ![1094199 / 262144, -14164227 / 2097152]
  step := !![-12821939 / 33554432, 5404979 / 4194304; 15494715 / 8388608, -6304229 / 8388608]
  out := !![10004431 / 1048576, -6735085 / 262144; -10001473 / 1048576, 3360433 / 131072]

/-- A network with simple weights. -/
@[expose] public def handmade : Net 2 2 where
  read := ![1, -1]
  step := !![-1, 1; 1, -1]
  out := !![1, -1; -1, 1]

private theorem isRight_two {N : Net h 2} {x : Fin 2 → ℝ} : N.IsRight x ↔ (x 0 < x 1 ∧ N.score x 1 < N.score x 0) ∨ (x 1 < x 0 ∧ N.score x 0 < N.score x 1) := by
  simp only [Net.IsRight, Fin.exists_fin_two, Fin.forall_fin_two]
  simp [and_comm]

private theorem score_two (N : Net 2 2) (x : Fin 2 → ℝ) (i : Fin 2) : N.score x i = N.out i 0 * max 0 (N.read 0 * x 1 + (N.step 0 0 * max 0 (N.read 0 * x 0) + N.step 0 1 * max 0 (N.read 1 * x 0))) +
    N.out i 1 * max 0 (N.read 1 * x 1 + (N.step 1 0 * max 0 (N.read 0 * x 0) + N.step 1 1 * max 0 (N.read 1 * x 0))) := by
  simp [Net.score, Net.hidden, Fin.sum_univ_two, List.ofFn_succ]

/-- **A network that is always right**, if the two numbers differ. -/
public theorem handmade_isRight {x : Fin 2 → ℝ} (hx : x 0 ≠ x 1) : handmade.IsRight x := by
  rw [isRight_two, score_two, score_two]
  simp only [handmade, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases le_total 0 (1 * x 0) with a | a <;> rcases le_total 0 (-1 * x 0) with b | b <;> simp only [a, b, max_eq_left, max_eq_right] <;>
  rcases max_cases 0 (1 * x 1 + (-1 * _ + 1 * _)) with ⟨c, c'⟩ | ⟨c, c'⟩ <;> rcases max_cases 0 (-1 * x 1 + (1 * _ + -1 * _)) with ⟨d, d'⟩ | ⟨d, d'⟩ <;> rw [c, d] <;>
  rcases lt_or_gt_of_ne hx with e | e <;> first | (left; constructor <;> linarith) | (right; constructor <;> linarith)

/-- The slopes of the two lines at which the trained network changes its answer: to the right and to the left of the origin. -/
@[expose] public noncomputable def slopeRight : ℝ := 10236609182155121281 / 10239957391405613056
/-- See `slopeRight`. -/
@[expose] public noncomputable def slopeLeft : ℝ := 655780773564893474883 / 655357273049959235584

private theorem wrong_iff {a b s t l : ℝ} (hl : l ≤ a) (A : a < b → t < s) (B : b < l → s < t) (C : l ≤ b → b < a → t ≤ s) : ¬((a < b ∧ t < s) ∨ (b < a ∧ s < t)) ↔ l ≤ b ∧ b ≤ a := by
  constructor
  · intro n
    refine ⟨not_lt.1 fun c => n (.inr ⟨c.trans_le hl, B c⟩), not_lt.1 fun c => n (.inl ⟨c, A c⟩)⟩
  · rintro ⟨h1, h2⟩ (⟨c, -⟩ | ⟨c, c'⟩)
    exacts [absurd c (not_lt.2 h2), absurd c' (not_lt.2 (C h1 c))]

/-- **Where the trained network is wrong**: between the line `x 1 = x 0` and a line next to it, and nowhere else. -/
public theorem trained_not_isRight_iff {x : Fin 2 → ℝ} : ¬ trained.IsRight x ↔ (0 < x 0 ∧ slopeRight * x 0 ≤ x 1 ∧ x 1 ≤ 1 * x 0) ∨ (x 0 < 0 ∧ slopeLeft * x 0 ≤ x 1 ∧ x 1 ≤ 1 * x 0) ∨ (x 0 = 0 ∧ x 1 = 0) := by
  rw [isRight_two, score_two, score_two]
  simp only [trained, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, slopeRight, slopeLeft, one_mul]
  generalize x 0 = a
  generalize x 1 = b
  rcases lt_trichotomy a 0 with s | s | s
  · rw [max_eq_left (show 1094199 / 262144 * a ≤ 0 by linarith), max_eq_right (show 0 ≤ -14164227 / 2097152 * a by linarith)]
    rw [wrong_iff (l := 655780773564893474883 / 655357273049959235584 * a) (by linarith)]
    · simp only [s, s.ne, s.not_gt, true_and, false_and, or_false, false_or]
    all_goals
      intros
      rcases max_cases 0 (1094199 / 262144 * b + (-12821939 / 33554432 * 0 + 5404979 / 4194304 * (-14164227 / 2097152 * a))) with ⟨c, c'⟩ | ⟨c, c'⟩ <;>
      rcases max_cases 0 (-14164227 / 2097152 * b + (15494715 / 8388608 * 0 + -6304229 / 8388608 * (-14164227 / 2097152 * a))) with ⟨d, d'⟩ | ⟨d, d'⟩ <;> rw [c, d] <;> linarith
  · subst s
    rw [wrong_iff (l := 0) le_rfl]
    · simp only [lt_irrefl, false_and, false_or, true_and]
      exact ⟨fun k => le_antisymm k.2 k.1, fun k => ⟨k.ge, k.le⟩⟩
    all_goals
      intros
      simp only [mul_zero, max_self, add_zero]
      rcases max_cases 0 (1094199 / 262144 * b) with ⟨c, c'⟩ | ⟨c, c'⟩ <;> rcases max_cases 0 (-14164227 / 2097152 * b) with ⟨d, d'⟩ | ⟨d, d'⟩ <;> rw [c, d] <;> linarith
  · rw [max_eq_right (show 0 ≤ 1094199 / 262144 * a by linarith), max_eq_left (show -14164227 / 2097152 * a ≤ 0 by linarith)]
    rw [wrong_iff (l := 10236609182155121281 / 10239957391405613056 * a) (by linarith)]
    · simp only [s, s.ne', s.not_gt, true_and, false_and, or_false]
    all_goals
      intros
      rcases max_cases 0 (1094199 / 262144 * b + (-12821939 / 33554432 * (1094199 / 262144 * a) + 5404979 / 4194304 * 0)) with ⟨c, c'⟩ | ⟨c, c'⟩ <;>
      rcases max_cases 0 (-14164227 / 2097152 * b + (15494715 / 8388608 * (1094199 / 262144 * a) + -6304229 / 8388608 * 0)) with ⟨d, d'⟩ | ⟨d, d'⟩ <;> rw [c, d] <;> linarith

/-- **The error rate, from the two lines.** The network is wrong between the line `x 1 = x 0` and the line with slope `r` to the right of the origin, and the line with slope `l` to the left of it. -/
public theorem errorRate_eq {N : Net h 2} {l r : ℝ} (hr : r ≤ 1) (hl : 1 ≤ l)
    (wrong : ∀ x, ¬ N.IsRight x ↔ (0 < x 0 ∧ r * x 0 ≤ x 1 ∧ x 1 ≤ 1 * x 0) ∨ (x 0 < 0 ∧ l * x 0 ≤ x 1 ∧ x 1 ≤ 1 * x 0) ∨ (x 0 = 0 ∧ x 1 = 0)) : N.errorRate = (arctan l - arctan r) / (2 * π) := by
  have mp : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) normalPair := measurePreserving_finTwoArrow _
  let R : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ r * p.1 ≤ p.2 ∧ p.2 ≤ 1 * p.1}
  let L : Set (ℝ × ℝ) := {p | p.1 < 0 ∧ l * p.1 ≤ p.2 ∧ p.2 ≤ 1 * p.1}
  have mR : MeasurableSet R := (measurableSet_lt measurable_const measurable_fst).inter ((measurableSet_le (by fun_prop) measurable_snd).inter (measurableSet_le measurable_snd (by fun_prop)))
  have mL : MeasurableSet L := (measurableSet_lt measurable_fst measurable_const).inter ((measurableSet_le (by fun_prop) measurable_snd).inter (measurableSet_le measurable_snd (by fun_prop)))
  have e : {x : Fin 2 → ℝ | ¬ N.IsRight x} = MeasurableEquiv.finTwoArrow ⁻¹' (R ∪ (L ∪ {(0, 0)})) := by
    ext x
    simp only [mem_ofPred_eq, wrong, mem_preimage, mem_union, mem_singleton_iff, MeasurableEquiv.finTwoArrow, R, L, Prod.ext_iff]
    rfl
  have : IsProbabilityMeasure normalPair := by unfold normalPair; infer_instance
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have : NullSingletonClass normalPair := by unfold normalPair; infer_instance
  have z : normalPair.real {((0 : ℝ), (0 : ℝ))} = 0 := by rw [measureReal_def, measure_singleton]; rfl
  rw [Net.errorRate, e, measureReal_def, mp.measure_preimage (mR.union (mL.union (measurableSet_singleton _))).nullMeasurableSet, ← measureReal_def,
    measureReal_union (disjoint_left.2 fun p hp hp' => ?_) (mL.union (measurableSet_singleton _)), measureReal_union (disjoint_left.2 fun p hp hp' => ?_) (measurableSet_singleton _), z,
    normalPair_wedge hr, normalPair_wedge_left hl]
  · ring
  · rw [mem_singleton_iff.1 hp'] at hp; exact lt_irrefl _ hp.1
  · rcases hp' with k | k
    · exact lt_asymm hp.1 k.1
    · rw [mem_singleton_iff.1 k] at hp; exact lt_irrefl _ hp.1

/-- **The error rate of the trained network, exactly.** -/
public theorem errorRate_trained : trained.errorRate = (arctan slopeLeft - arctan slopeRight) / (2 * π) :=
  errorRate_eq (by unfold slopeRight; norm_num) (by unfold slopeLeft; norm_num) fun _ => trained_not_isRight_iff

/-- **One error in about 12,914.6 inputs.** -/
public theorem errorRate_trained_mem : trained.errorRate ∈ Ioo (1 / 12915 : ℝ) (1 / 12914) := by
  set t : ℝ := (slopeLeft - slopeRight) / (1 + slopeLeft * slopeRight) with ht
  have e : arctan slopeLeft - arctan slopeRight = arctan t := by
    rw [sub_eq_add_neg, ← arctan_neg, arctan_add (by unfold slopeLeft slopeRight; norm_num)]
    congr 1; rw [ht]; ring
  have t1 : 0.00048651644 < t := by rw [ht]; unfold slopeLeft slopeRight; norm_num
  have t2 : t < 0.00048651646 := by rw [ht]; unfold slopeLeft slopeRight; norm_num
  have t0 : 0 < t := by linarith
  have a0 : 0 < arctan t := arctan_pos.2 t0
  have up : arctan t < t := by simpa using lt_tan a0 (arctan_lt_pi_div_two t)
  have low : 0.0004865163 < arctan t := by
    refine lt_trans ?_ (sin_lt a0)
    rw [sin_arctan, lt_div_iff₀ (by positivity)]
    have : √(1 + t ^ 2) ≤ 1 + t ^ 2 := sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg t]⟩
    nlinarith
  rw [errorRate_trained, e]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith [pi_lt_d6]
  · rw [div_lt_iff₀ (by positivity)]; linarith [pi_gt_d6]

/-- The network with simple weights has error rate `0`. -/
public theorem errorRate_handmade : handmade.errorRate = 0 := by
  rw [errorRate_eq (l := 1) (r := 1) le_rfl le_rfl fun x => ?_, sub_self, zero_div]
  have : ¬ handmade.IsRight x ↔ x 0 = x 1 := ⟨fun k => not_not.1 fun c => k (handmade_isRight c), fun e k => by
    rcases isRight_two.1 k with ⟨c, -⟩ | ⟨c, -⟩
    exacts [c.ne e, c.ne' e]⟩
  rw [this]
  constructor
  · intro e
    rcases lt_trichotomy (x 0) 0 with s | s | s
    exacts [.inr (.inl ⟨s, by rw [e, one_mul], by rw [e, one_mul]⟩), .inr (.inr ⟨s, e ▸ s⟩), .inl ⟨s, by rw [e, one_mul], by rw [e, one_mul]⟩]
  · rintro (⟨-, k1, k2⟩ | ⟨-, k1, k2⟩ | ⟨k1, k2⟩) <;> linarith

end AISafetyAtlas.Learning.SecondArgmax

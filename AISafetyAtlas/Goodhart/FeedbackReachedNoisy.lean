module

public import AISafetyAtlas.Goodhart.FeedbackReached
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# The limit for comparisons is reached with noisy labels too

People do not always prefer the better answer. In the model of Bradley and Terry the better answer of a pair is preferred with the chance
`1 / (1 + exp (-d / β))`, where `d` is the difference of the rewards. `β` is the width of the noise.

* `reached_by_noisy_comparisons` -- for each width of the noise, `ρ` standard deviations of the rewards, there is a constant `c > 0` such that the
  limit is reached up to `c`: there are at most `M` pairs, a policy that knows nothing and a metric computed from the noisy labels, such that every best policy
  against the metric within the budget `K` gains at least `c * √(v * min K (log (p * √(2 * M))))`. `c` depends on `ρ` only.
* `champion_loss_le` -- what noise costs: the answer with most wins is on average worth at most `noiseCost ρ n` standard deviations less than the best of
  `n` answers that were all compared with each other. `tendsto_noiseCost` shows that this goes to `0` as `n` grows. `champion_labelled_ge` is the same with a floor for the best one.

So noise changes the constant and not the form of the law. No pair is labelled twice: an answer meets many others, and in the limit its errors average out.
**These are statements about the form of the law and not about numbers.** `noiseCost` is far above 1 for every number of answers that people can compare (for `ρ = 1` and `n = 1000` about
`9 * 10 ^ 7`), and there the proof uses the label of a single pair.

## Scope

As in `AISafetyAtlas.Goodhart.FeedbackReached`, and for given rewards the labels of different pairs are independent (`BradleyTerry`). A mistake
that all labels share is outside the statement. The constant is not computed. The one that the proof gives falls to `0` as the noise grows, and is also very small if there is little noise.
The upper bound is `AISafetyAtlas.Goodhart.FeedbackLimit.gain_le_of_comparisons`, or `FeedbackReached.gain_informed_le` for the policies used here.

## Provenance

A. Aouad, A. El Gadarri and V. F. Farias, *Revisiting scaling laws for reward optimization*, arXiv:2609.38526v1, 2026, Theorem 3, equation (7), proof in
Appendix A.3. The proof is theirs: score each answer by its wins, bound the errors with the inequality of Hoeffding, and use one label if few answers are
compared. Here pairs, policy and metric do not depend on `K`, and two answers need only be admissible together with a chance of at most `p ^ 2`.
Their Corollary 4 is not here. No novelty is claimed.
-/

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AISafetyAtlas.Goodhart.FeedbackReachedNoisy

open FeedbackLimit InformedPolicy FeedbackReached

universe u v w

section Sigmoid

/-- The logistic function rises at least with the slope `exp (-B) / 4` between `-B` and `B`. -/
private theorem sigmoid_sub_ge {B x y : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) (hxy : x ≤ y) :
    Real.exp (-B) / 4 * (y - x) ≤ Real.sigmoid y - Real.sigmoid x := by
  refine (convex_Icc (-B) B).mul_sub_le_image_sub_of_le_deriv continuous_sigmoid.continuousOn differentiable_sigmoid.differentiableOn
    (fun z hz => ?_) x (abs_le.1 hx) y (abs_le.1 hy) hxy
  rw [interior_Icc] at hz
  rw [Real.deriv_sigmoid]
  dsimp only
  have h1 : ∀ w : ℝ, 0 ≤ w → w ≤ B → Real.exp (-B) / 4 ≤ Real.sigmoid w * (1 - Real.sigmoid w) := by
    intro w hw hwB
    have h2 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 : 0 < Real.exp (-w) := Real.exp_pos _
    have h4 : Real.sigmoid w * (1 - Real.sigmoid w) = Real.exp (-w) / (1 + Real.exp (-w)) ^ 2 := by
      rw [Real.sigmoid_def]; field_simp; ring
    rw [h4, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h5 : Real.exp (-B) ≤ Real.exp (-w) := Real.exp_le_exp.2 (by linarith)
    have h6 : (1 + Real.exp (-w)) ^ 2 ≤ 4 := by nlinarith
    calc _ ≤ Real.exp (-w) * 4 := by gcongr
      _ = _ := by ring
  rcases le_total 0 z with h | h
  · exact h1 z h hz.2.le
  · have h2 := h1 (-z) (by linarith) (by linarith [hz.1])
    rw [Real.sigmoid_neg] at h2
    linarith

end Sigmoid

section Labels

variable {ι : Type u} {U : Type v} [MeasurableSpace U]

/-- **Labels with noise after Bradley and Terry.** For given rewards the labels of different pairs are independent, and the first answer of a pair is
preferred with the chance `1 / (1 + exp (-(difference of the rewards) / β))`. -/
public structure BradleyTerry (QU : Measure U) (β : ℝ) (label : (ι → ℝ) × U → ι × ι → Bool) : Prop where
  measurable : Measurable label
  indep : ∀ r, iIndepFun (fun q u => label (r, u) q) QU
  chance : ∀ r q, QU.real {u | label (r, u) q = true} = Real.sigmoid ((r q.1 - r q.2) / β)

/-- The labels of the pairs of `E`. The other pairs get no label, written `false`. -/
@[expose] public def labelled [DecidableEq ι] (E : Finset (ι × ι)) (label : (ι → ℝ) × U → ι × ι → Bool) (z : (ι → ℝ) × U) (q : ι × ι) : Bool :=
  decide (q ∈ E) && label z q

public theorem measurable_labelled [DecidableEq ι] (E : Finset (ι × ι)) {label : (ι → ℝ) × U → ι × ι → Bool} (h : Measurable label) :
    Measurable (labelled E label) := by
  refine measurable_pi_lambda _ fun q => ?_
  have h1 : Measurable fun z => label z q := (measurable_pi_apply q).comp h
  exact (measurable_of_countable fun b : Bool => decide (q ∈ E) && b).comp h1

variable {QU : Measure U} [IsProbabilityMeasure QU] {β : ℝ} {label : (ι → ℝ) × U → ι × ι → Bool} {e : ι → ℕ} {S : Finset ι}

/-- The pair that was labelled to compare `i` with `j`. -/
private def pairOf (e : ι → ℕ) (i j : ι) : ι × ι := if e i < e j then (i, j) else (j, i)

private theorem pairOf_injective (i : ι) : Function.Injective (pairOf e i) := by
  intro j k h
  simp only [pairOf] at h
  split_ifs at h with h1 h2 h2
  · exact (Prod.ext_iff.1 h).2
  · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
    dsimp only at h3 h4
    rw [h4] at h1; exact absurd h1 (lt_irrefl _)
  · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
    dsimp only at h3 h4
    rw [← h4] at h2; exact absurd h2 (lt_irrefl _)
  · exact (Prod.ext_iff.1 h).1

/-- `1` if `i` beats `j`, as a function of the label of their pair. -/
private def score (e : ι → ℕ) (i j : ι) (b : Bool) : ℝ := if (if e i < e j then b else !b) then 1 else 0

omit [MeasurableSpace U] in
private theorem beats_labelled [DecidableEq ι] (he : e.Injective) (z : (ι → ℝ) × U) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    (if beats e (labelled (pairsOf e S) label z) i j then (1 : ℝ) else 0) = score e i j (label z (pairOf e i j)) := by
  rcases lt_or_gt_of_ne (fun h => hij (he h)) with h | h
  · simp [beats, labelled, pairsOf, hi, hj, h, h.not_gt, score, pairOf]
  · simp [beats, labelled, pairsOf, hi, hj, h, h.not_gt, score, pairOf]

private theorem integral_score (hl : BradleyTerry QU β label) (r : ι → ℝ) (he : e.Injective) {i j : ι} (hij : i ≠ j) :
    ∫ u, score e i j (label (r, u) (pairOf e i j)) ∂QU = Real.sigmoid ((r i - r j) / β) := by
  have hm : ∀ q, Measurable fun u => label (r, u) q := fun q =>
    (measurable_pi_apply q).comp (hl.measurable.comp (by fun_prop))
  have hs : ∀ q, MeasurableSet {u | label (r, u) q = true} := fun q => (hm q) (measurableSet_singleton true)
  have h1 : ∀ q, ∫ u, ({u | label (r, u) q = true}.indicator (fun _ => (1 : ℝ))) u ∂QU = Real.sigmoid ((r q.1 - r q.2) / β) := by
    intro q
    rw [integral_indicator_const _ (hs q), smul_eq_mul, mul_one, hl.chance]
  rcases lt_or_gt_of_ne (fun h => hij (he h)) with h | h
  · rw [← h1 (i, j)]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp [score, pairOf, h, indicator]
  · have h2 : ∀ u, score e i j (label (r, u) (pairOf e i j)) = 1 - ({u | label (r, u) (j, i) = true}.indicator (fun _ => (1 : ℝ))) u := by
      intro u
      by_cases hb : label (r, u) (j, i) = true <;> simp [score, pairOf, h.not_gt, indicator, hb]
    simp only [h2]
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator (hs _)), h1]
    simp only [integral_const, probReal_univ, one_smul]
    rw [← Real.sigmoid_neg]; congr 1; ring

/-- **The share of wins is close to its mean.** -/
private theorem wins_close [DecidableEq ι] (hl : BradleyTerry QU β label) (r : ι → ℝ) (he : e.Injective) {i : ι} (hi : i ∈ S) {t : ℝ} (ht : 0 ≤ t) :
    QU.real {u | t * S.card ≤ |(wins e S (labelled (pairsOf e S) label (r, u)) i : ℝ) - ∑ j ∈ S.erase i, Real.sigmoid ((r i - r j) / β)|} ≤
      2 * Real.exp (-(2 * t ^ 2 * S.card)) := by
  have hS : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩
  let X : ι → U → ℝ := fun j u => score e i j (label (r, u) (pairOf e i j))
  have hXm : ∀ j, Measurable (X j) := fun j =>
    (measurable_of_countable (score e i j)).comp ((measurable_pi_apply _).comp (hl.measurable.comp (by fun_prop)))
  have hind : iIndepFun X QU :=
    ((hl.indep r).precomp (pairOf_injective (e := e) i)).comp (fun j => score e i j) fun j => measurable_of_countable _
  have hX01 : ∀ j u, X j u ∈ Icc (0 : ℝ) 1 := fun j u => by simp only [X, score]; split_ifs <;> simp
  have hsub : ∀ j, HasSubgaussianMGF (fun u => X j u - ∫ u, X j u ∂QU) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) QU := fun j =>
    hasSubgaussianMGF_of_mem_Icc (hXm j).aemeasurable (.of_forall fun u => hX01 j u)
  have hind1 : iIndepFun (fun j u => X j u - ∫ u, X j u ∂QU) QU := hind.comp (fun j x => x - ∫ u, X j u ∂QU) fun j => by fun_prop
  have hind2 : iIndepFun (fun j u => -(X j u - ∫ u, X j u ∂QU)) QU := hind1.comp (fun _ x => -x) fun j => by fun_prop
  have hwins : ∀ u, (wins e S (labelled (pairsOf e S) label (r, u)) i : ℝ) = ∑ j ∈ S.erase i, X j u := by
    intro u
    have h1 : ¬beats e (labelled (pairsOf e S) label (r, u)) i i := by simp [beats]
    rw [wins, ← Finset.sum_boole, ← Finset.add_sum_erase _ _ hi, if_neg h1, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact beats_labelled he (r, u) hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  have hdev : ∀ u, (wins e S (labelled (pairsOf e S) label (r, u)) i : ℝ) - ∑ j ∈ S.erase i, Real.sigmoid ((r i - r j) / β) =
      ∑ j ∈ S.erase i, (X j u - ∫ u, X j u ∂QU) := by
    intro u
    rw [hwins, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← integral_score hl r he (Finset.ne_of_mem_erase hj).symm]
  have hbound : Real.exp (-(t * S.card) ^ 2 / (2 * ((∑ j ∈ S.erase i, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ))) ≤ Real.exp (-(2 * t ^ 2 * S.card)) ∨ S.erase i = ∅ := by
    rcases (S.erase i).eq_empty_or_nonempty with h | h
    · exact .inr h
    refine .inl (Real.exp_le_exp.2 ?_)
    have h1 : (0 : ℝ) < (S.erase i).card := by exact_mod_cast h.card_pos
    have h2 : ((S.erase i).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
    have h3 : ((∑ j ∈ S.erase i, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (S.erase i).card * (1 / 4) := by
      rw [Finset.sum_const, nsmul_eq_mul]; push_cast; norm_num
    rw [h3, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have h4 : 0 ≤ t ^ 2 * S.card := by positivity
    nlinarith
  rcases hbound with hbound | hemp
  · have h1 := (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind1 (s := S.erase i) (fun j _ => hsub j) (ε := t * S.card) (by positivity)).trans hbound
    have h2 := (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind2 (s := S.erase i) (fun j _ => (hsub j).neg) (ε := t * S.card) (by positivity)).trans hbound
    refine (measureReal_mono (s₂ := {u | t * S.card ≤ ∑ j ∈ S.erase i, (X j u - ∫ u, X j u ∂QU)} ∪
      {u | t * S.card ≤ ∑ j ∈ S.erase i, -(X j u - ∫ u, X j u ∂QU)}) fun u hu => ?_).trans ((measureReal_union_le _ _).trans (by linarith))
    simp only [mem_ofPred_eq, hdev] at hu
    rcases le_abs.1 hu with h | h
    · exact .inl h
    · refine .inr ?_
      simp only [mem_ofPred_eq, Finset.sum_neg_distrib]; exact h
  · rcases ht.eq_or_lt with h0 | h0
    · refine measureReal_le_one.trans ?_
      rw [← h0]; norm_num
    · refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)
      convert measureReal_empty
      ext u
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      rw [hdev, hemp, Finset.sum_empty, abs_zero]
      positivity

/-- If all shares of wins are close to their means and all rewards are within `b` of the average, the answer with most wins is nearly the best one. -/
private theorem champion_near [DecidableEq ι] [Nonempty ι] (hβ : 0 < β) {W : Finset ι} (hW : W.Nonempty) (hWS : W ⊆ S) {r : ι → ℝ} {m b t : ℝ}
    {T : ι × ι → Bool} (hr : ∀ i ∈ S, |r i - m| ≤ b)
    (hT : ∀ i ∈ S, |(wins e S T i : ℝ) - ∑ j ∈ S.erase i, Real.sigmoid ((r i - r j) / β)| ≤ t * S.card) :
    W.sup' hW r - r (champion e S T W) ≤ 8 * β * t * Real.exp (2 * b / β) := by
  obtain ⟨k, hk, hkmax⟩ := W.exists_mem_eq_sup' hW r
  set J := champion e S T W
  have hJ : J ∈ W := champion_mem _ _ _ hW
  have hle : r J ≤ r k := hkmax ▸ Finset.le_sup' r hJ
  have hS : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨J, hWS hJ⟩
  have hw : (wins e S T k : ℝ) ≤ wins e S T J := by exact_mod_cast wins_le_champion e S T hk
  have h1 := (abs_le.1 (hT k (hWS hk))).1
  have h2 := (abs_le.1 (hT J (hWS hJ))).2
  have hfull : ∀ i ∈ S, ∑ j ∈ S.erase i, Real.sigmoid ((r i - r j) / β) = ∑ j ∈ S, Real.sigmoid ((r i - r j) / β) - 2⁻¹ := by
    intro i hi
    rw [← Finset.add_sum_erase _ _ hi]; simp
  rw [hfull k (hWS hk)] at h1
  rw [hfull J (hWS hJ)] at h2
  have h3 : ∑ j ∈ S, Real.exp (-(2 * b / β)) / 4 * ((r k - r J) / β) ≤
      ∑ j ∈ S, (Real.sigmoid ((r k - r j) / β) - Real.sigmoid ((r J - r j) / β)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hb : ∀ i ∈ S, |(r i - r j) / β| ≤ 2 * b / β := by
      intro i hi
      rw [abs_div, abs_of_pos hβ]
      gcongr
      have h4 := abs_le.1 (hr i hi)
      have h5 := abs_le.1 (hr j hj)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h4 := sigmoid_sub_ge (hb J (hWS hJ)) (hb k (hWS hk)) (by gcongr)
    calc _ = Real.exp (-(2 * b / β)) / 4 * ((r k - r j) / β - (r J - r j) / β) := by ring
      _ ≤ _ := h4
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib] at h3
  have h4 : (S.card : ℝ) * (Real.exp (-(2 * b / β)) / 4 * ((r k - r J) / β)) ≤ S.card * (2 * t) := by linarith
  have h5 := le_of_mul_le_mul_left h4 hS
  rw [hkmax]
  have h6 : Real.exp (-(2 * b / β)) * Real.exp (2 * b / β) = 1 := by rw [← Real.exp_add]; simp
  have h7 : 0 < Real.exp (2 * b / β) := Real.exp_pos _
  calc r k - r J = Real.exp (-(2 * b / β)) / 4 * ((r k - r J) / β) * (4 * β * Real.exp (2 * b / β)) := by
        field_simp
        linear_combination (-(r k - r J)) * h6
    _ ≤ 2 * t * (4 * β * Real.exp (2 * b / β)) := by gcongr
    _ = _ := by ring

end Labels

section Loss

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {U : Type v} [MeasurableSpace U] {QU : Measure U} [IsProbabilityMeasure QU]
  {label : (ι → ℝ) × U → ι × ι → Bool} {e : ι → ℕ} {S : Finset ι}

/-- What the noise can cost, in standard deviations, if `n` answers are compared and the noise is `ρ` standard deviations wide. -/
@[expose] public noncomputable def noiseCost (ρ : ℝ) (n : ℕ) : ℝ :=
  8 * ρ * √(3 * Real.log n / n) * Real.exp (2 * √(12 * Real.log n) / ρ) + 4 / n

/-- The cost of the noise vanishes as more answers are compared. -/
public theorem tendsto_noiseCost (ρ : ℝ) : Tendsto (noiseCost ρ) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => √(Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun L : ℝ => 8 * ρ * √3 * (L * Real.exp (2 * √12 / ρ * L - L ^ 2 / 2))) atTop (𝓝 0) := by
    rw [← mul_zero (8 * ρ * √3)]
    refine Tendsto.const_mul _ ?_
    have h2 : Tendsto (fun L : ℝ => L ^ 1 * Real.exp (-L)) atTop (𝓝 0) := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine squeeze_zero' ((eventually_ge_atTop 0).mono fun L hL => by positivity) ?_ h2
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (2 * (2 * √12 / ρ + 1))] with L hL hL2
    rw [pow_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hL
    nlinarith
  have h3 : Tendsto (fun n : ℕ => (4 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 4
  have h4 := (h1.comp hlog).add h3
  rw [add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h5 : Real.exp (-(√(Real.log n) ^ 2 / 2)) = 1 / √n := by
    rw [Real.sq_sqrt hl, Real.exp_neg, ← Real.log_sqrt hn0.le, Real.exp_log (Real.sqrt_pos.2 hn0), one_div]
  simp only [Function.comp, noiseCost]
  congr 1
  rw [sub_eq_add_neg, Real.exp_add, h5, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12)]
  rw [show 2 * √12 / ρ * √(Real.log n) = 2 * (√12 * √(Real.log n)) / ρ by ring]
  ring

/-- **What the noise costs.** With noisy labels the answer with most wins is on average worth at most `noiseCost ρ |S|` standard deviations less than the best one. -/
public theorem champion_loss_le [Nonempty ι] {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (hl : BradleyTerry QU (ρ * √v) label)
    (he : e.Injective) (hS2 : 2 ≤ S.card) {W : Finset ι} (hW : W.Nonempty) (hWS : W ⊆ S) :
    ∫ z, (W.sup' hW z.1 - m) ∂(Measure.pi fun _ => gaussianReal m v).prod QU - noiseCost ρ S.card * √v ≤
      ∫ z, (z.1 (champion e S (labelled (pairsOf e S) label z) W) - m) ∂(Measure.pi fun _ => gaussianReal m v).prod QU := by
  set P := Measure.pi fun _ : ι => gaussianReal m v
  set R := P.prod QU
  set σ := √(v : ℝ)
  have hσ : 0 < σ := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  have hσ2 : σ ^ 2 = v := Real.sq_sqrt v.2
  set n : ℝ := (S.card : ℝ) with hn
  have hn2 : (2 : ℝ) ≤ n := by rw [hn]; exact_mod_cast hS2
  have hn0 : 0 < n := by linarith
  set ℓ := Real.log n
  have hℓ : 0 < ℓ := Real.log_pos (by linarith)
  set t := √(3 * ℓ / n)
  have ht2 : t ^ 2 = 3 * ℓ / n := Real.sq_sqrt (by positivity)
  set b := σ * √(12 * ℓ)
  have hb0 : 0 ≤ b := by positivity
  have hb2 : b ^ 2 = v * (12 * ℓ) := by rw [mul_pow, hσ2, Real.sq_sqrt (by positivity)]
  have hβ : 0 < ρ * σ := by positivity
  let J : (ι → ℝ) × U → ι := fun z => champion e S (labelled (pairsOf e S) label z) W
  have hJW : ∀ z, J z ∈ W := fun z => champion_mem _ _ _ hW
  have hd : Measurable (labelled (pairsOf e S) label) := measurable_labelled _ hl.measurable
  have hR : ∀ i, Integrable (fun z : (ι → ℝ) × U => z.1 i - m) R := fun i => integrable_reward (P := fun _ => gaussianReal m v) (fun _ => integrable_normal m v) i
  have hR2 : ∀ i, Integrable (fun z : (ι → ℝ) × U => (z.1 i - m) ^ 2) R ∧ ∫ z : (ι → ℝ) × U, (z.1 i - m) ^ 2 ∂R = v := by
    intro i
    have h := (measurePreserving_eval (fun _ : ι => gaussianReal m v) i).comp (measurePreserving_fst (μ := P) (ν := QU))
    have h1 : Integrable (fun r : ℝ => (r - m) ^ 2) (gaussianReal m v) := by
      have := ((memLp_id_gaussianReal (μ := m) (v := v) 2).sub (memLp_const m)).integrable_sq
      exact this
    refine ⟨h.integrable_comp_of_integrable h1, ?_⟩
    have h2 : ∫ r, (r - m) ^ 2 ∂gaussianReal m v = v := by
      have h3 := variance_fun_id_gaussianReal (μ := m) (v := v)
      rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h3
      exact h3
    rw [← h2, ← h.map_eq, integral_map h.measurable.aemeasurable (by fun_prop)]
    rfl
  -- the bad events
  let far : ι → Set ((ι → ℝ) × U) := fun i => {z | b ≤ |z.1 i - m|}
  let off : ι → Set ((ι → ℝ) × U) := fun i =>
    {z | t * n ≤ |(wins e S (labelled (pairsOf e S) label z) i : ℝ) - ∑ j ∈ S.erase i, Real.sigmoid ((z.1 i - z.1 j) / (ρ * σ))|}
  have hfarm : ∀ i, MeasurableSet (far i) := fun i => measurableSet_le (by fun_prop) (by fun_prop)
  have hoffm : ∀ i, MeasurableSet (off i) := fun i => by
    have h1 : Measurable fun z => (wins e S (labelled (pairsOf e S) label z) i : ℝ) := (measurable_of_countable fun T => (wins e S T i : ℝ)).comp hd
    have h2 : Measurable fun z : (ι → ℝ) × U => ∑ j ∈ S.erase i, Real.sigmoid ((z.1 i - z.1 j) / (ρ * σ)) :=
      Finset.measurable_sum _ fun j _ => continuous_sigmoid.measurable.comp (by fun_prop)
    exact measurableSet_le measurable_const (by fun_prop)
  have hexp6 : Real.exp (-(6 * ℓ)) = (n ^ 6)⁻¹ := by
    rw [Real.exp_neg, show 6 * ℓ = ((6 : ℕ) : ℝ) * ℓ by norm_num, Real.exp_nat_mul, Real.exp_log hn0]
  have hfar : ∀ i, R.real (far i) ≤ 2 * (n ^ 6)⁻¹ := by
    intro i
    have h := (measurePreserving_eval (fun _ : ι => gaussianReal m v) i).comp (measurePreserving_fst (μ := P) (ν := QU))
    have h1 : R.real (far i) = (gaussianReal m v).real {r | b ≤ |r - m|} := by
      rw [← h.map_eq, map_measureReal_apply h.measurable (measurableSet_le (by fun_prop) (by fun_prop))]; rfl
    have hsub := subgaussian_gaussianReal m v
    have h2 := hsub.measure_ge_le hb0
    have h3 := hsub.neg.measure_ge_le hb0
    have h4 : Real.exp (-b ^ 2 / (2 * v)) = (n ^ 6)⁻¹ := by
      rw [← hexp6]; congr 1
      have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
      rw [hb2]; field_simp; ring
    rw [h4] at h2 h3
    rw [h1]
    refine (measureReal_mono (s₂ := {r | b ≤ r - m} ∪ {r | b ≤ (-fun r => r - m) r}) fun r hr => ?_).trans ((measureReal_union_le _ _).trans (by linarith))
    rcases le_abs.1 (show b ≤ |r - m| from hr) with h | h
    · exact .inl h
    · exact .inr h
  have hoff : ∀ i ∈ S, R.real (off i) ≤ 2 * (n ^ 6)⁻¹ := by
    intro i hi
    have h1 : R.real (off i) = ∫ r, QU.real {u | (r, u) ∈ off i} ∂P := by
      rw [measureReal_def, Measure.prod_apply (hoffm i), ← integral_toReal]
      · rfl
      · exact (measurable_measure_prodMk_left (hoffm i)).aemeasurable
      · exact .of_forall fun r => measure_lt_top _ _
    rw [h1]
    calc _ ≤ ∫ _, 2 * (n ^ 6)⁻¹ ∂P := by
          refine integral_mono_of_nonneg (.of_forall fun r => measureReal_nonneg) (integrable_const _) (.of_forall fun r => ?_)
          refine (wins_close hl r he hi (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
          rw [← hexp6]; congr 2
          rw [show √(3 * ℓ / n) = t from rfl, ht2, ← hn]; field_simp; ring
      _ = _ := by simp
  set bad : Set ((ι → ℝ) × U) := ⋃ i ∈ S, (far i ∪ off i)
  have hbadm : MeasurableSet bad := Finset.measurableSet_biUnion _ fun i _ => (hfarm i).union (hoffm i)
  have hbad : R.real bad ≤ 4 * (n ^ 5)⁻¹ := by
    calc _ ≤ ∑ i ∈ S, R.real (far i ∪ off i) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ S, 4 * (n ^ 6)⁻¹ := Finset.sum_le_sum fun i hi => by
          have := measureReal_union_le (μ := R) (far i) (off i)
          linarith [hfar i, hoff i hi]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← hn]; field_simp
  -- the loss
  let X : (ι → ℝ) × U → ℝ := fun z => W.sup' hW z.1 - z.1 (J z)
  have hX0 : ∀ z, 0 ≤ X z := fun z => sub_nonneg.2 (Finset.le_sup' z.1 (hJW z))
  have hXle : ∀ z, X z ^ 2 ≤ 4 * n * ∑ i ∈ S, (z.1 i - m) ^ 2 := by
    intro z
    obtain ⟨k, hk, hke⟩ := W.exists_mem_eq_sup' hW z.1
    have h1 : X z ≤ 2 * ∑ i ∈ S, |z.1 i - m| := by
      have h2 := Finset.single_le_sum (f := fun i => |z.1 i - m|) (fun i _ => abs_nonneg _) (hWS hk)
      have h3 := Finset.single_le_sum (f := fun i => |z.1 i - m|) (fun i _ => abs_nonneg _) (hWS (hJW z))
      have h4 := le_abs_self (z.1 k - m)
      have h5 := neg_abs_le (z.1 (J z) - m)
      simp only [X, hke]
      linarith
    have h2 : (∑ i ∈ S, |z.1 i - m|) ^ 2 ≤ n * ∑ i ∈ S, (z.1 i - m) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => |z.1 i - m|)
      simpa only [sq_abs] using this
    calc _ ≤ (2 * ∑ i ∈ S, |z.1 i - m|) ^ 2 := pow_le_pow_left₀ (hX0 z) h1 2
      _ = 4 * (∑ i ∈ S, |z.1 i - m|) ^ 2 := by ring
      _ ≤ 4 * (n * ∑ i ∈ S, (z.1 i - m) ^ 2) := by gcongr
      _ = _ := by ring
  set δ := 8 * (ρ * σ) * t * Real.exp (2 * b / (ρ * σ))
  have hδ0 : 0 ≤ δ := by positivity
  set lam := σ * n ^ 3
  have hlam : 0 < lam := by positivity
  have hpt : ∀ z, X z ≤ δ + (4 * n * ∑ i ∈ S, (z.1 i - m) ^ 2) / (2 * lam) + bad.indicator (fun _ => lam / 2) z := by
    intro z
    have h0 : 0 ≤ (4 * n * ∑ i ∈ S, (z.1 i - m) ^ 2) / (2 * lam) :=
      div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
    by_cases hz : z ∈ bad
    · rw [indicator_of_mem hz]
      have h1 : X z ≤ X z ^ 2 / (2 * lam) + lam / 2 := by
        have : 0 ≤ (X z - lam) ^ 2 / (2 * lam) := by positivity
        have h2 : (X z - lam) ^ 2 / (2 * lam) = X z ^ 2 / (2 * lam) + lam / 2 - X z := by field_simp; ring
        linarith
      have h2 : X z ^ 2 / (2 * lam) ≤ (4 * n * ∑ i ∈ S, (z.1 i - m) ^ 2) / (2 * lam) := by gcongr; exact hXle z
      linarith
    · rw [indicator_of_notMem hz, add_zero]
      have h1 : ∀ i ∈ S, z ∉ far i ∧ z ∉ off i := by
        intro i hi
        rw [← not_or]
        exact fun h => hz (mem_biUnion hi h)
      have h2 := champion_near (β := ρ * σ) hβ hW hWS (r := z.1) (m := m) (b := b) (t := t) (T := labelled (pairsOf e S) label z)
        (fun i hi => (not_le.1 (h1 i hi).1).le) (fun i hi => (not_le.1 (h1 i hi).2).le)
      change X z ≤ δ at h2
      linarith
  have hsup : Integrable (fun z : (ι → ℝ) × U => W.sup' hW z.1 - m) R := by
    refine Integrable.mono' (integrable_finsetSum W fun i _ => (hR i).abs) ?_ (.of_forall fun z => ?_)
    · have h := Finset.measurable_sup' hW (f := fun (i : ι) (z : (ι → ℝ) × U) => z.1 i) fun i _ => by fun_prop
      have h2 : (fun z : (ι → ℝ) × U => W.sup' hW z.1) = W.sup' hW fun (i : ι) (z : (ι → ℝ) × U) => z.1 i := by ext z; simp [Finset.sup'_apply]
      rw [← h2] at h
      exact (h.sub_const m).aestronglyMeasurable
    · obtain ⟨j, hj, hj2⟩ := W.exists_mem_eq_sup' hW z.1
      rw [hj2, Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun i => |z.1 i - m|) (fun i _ => abs_nonneg _) hj
  have hbig : Integrable (fun z : (ι → ℝ) × U => δ + (4 * n * ∑ i ∈ S, (z.1 i - m) ^ 2) / (2 * lam) + bad.indicator (fun _ => lam / 2) z) R :=
    ((integrable_const _).add (((integrable_finsetSum S fun i _ => (hR2 i).1).const_mul _).div_const _)).add ((integrable_const _).indicator hbadm)
  have hpick : Integrable (fun z : (ι → ℝ) × U => z.1 (J z) - m) R := by
    have : (fun z : (ι → ℝ) × U => z.1 (J z) - m) = fun z => ∑ i, (if J z = i then (1 : ℝ) else 0) * (z.1 i - m) := by
      ext z; simp
    rw [this]
    refine integrable_finsetSum _ fun i _ => Integrable.bdd_mul (c := 1) (hR i) ?_ (.of_forall fun z => ?_)
    · exact ((measurable_of_countable fun T : ι × ι → Bool => if champion e S T W = i then (1 : ℝ) else 0).comp hd).aestronglyMeasurable
    · split_ifs <;> simp
  have hloss : ∫ z, (W.sup' hW z.1 - m) ∂R - ∫ z, (z.1 (J z) - m) ∂R ≤ noiseCost ρ S.card * σ := by
    rw [← integral_sub hsup hpick]
    calc _ ≤ ∫ z, (δ + (4 * n * ∑ i ∈ S, (z.1 i - m) ^ 2) / (2 * lam) + bad.indicator (fun _ => lam / 2) z) ∂R := by
          refine integral_mono (hsup.sub hpick) hbig fun z => ?_
          have := hpt z
          simp only [X] at this
          linarith
      _ = δ + (4 * n * (n * v)) / (2 * lam) + R.real bad * (lam / 2) := by
          have hq1 : Integrable (fun z : (ι → ℝ) × U => (4 * n * ∑ i ∈ S, (z.1 i - m) ^ 2) / (2 * lam)) R :=
            ((integrable_finsetSum S fun i _ => (hR2 i).1).const_mul _).div_const _
          have hq2 : Integrable (fun z : (ι → ℝ) × U => δ + (4 * n * ∑ i ∈ S, (z.1 i - m) ^ 2) / (2 * lam)) R := (integrable_const _).add hq1
          have hq3 : ∫ z : (ι → ℝ) × U, (4 * n * ∑ i ∈ S, (z.1 i - m) ^ 2) / (2 * lam) ∂R = (4 * n * (n * v)) / (2 * lam) := by
            rw [integral_div, integral_const_mul, integral_finsetSum _ fun i _ => (hR2 i).1]
            simp only [(hR2 _).2, Finset.sum_const, nsmul_eq_mul, ← hn]
          rw [integral_add hq2 ((integrable_const _).indicator hbadm), integral_add (integrable_const _) hq1, hq3, integral_indicator_const _ hbadm,
            integral_const, probReal_univ, one_smul, smul_eq_mul]
      _ ≤ δ + 2 * σ / n + 2 * σ / n := by
          have h1 : (4 * n * (n * v)) / (2 * lam) = 2 * σ / n := by
            simp only [lam]; rw [← hσ2]; field_simp; ring
          have h2 : R.real bad * (lam / 2) ≤ 4 * (n ^ 5)⁻¹ * (lam / 2) := by gcongr
          have h3 : 4 * (n ^ 5)⁻¹ * (lam / 2) = 2 * σ / n ^ 2 := by simp only [lam]; field_simp; ring
          have h4 : 2 * σ / n ^ 2 ≤ 2 * σ / n := by gcongr; nlinarith
          linarith
      _ = _ := by
          have h1 : 2 * b / (ρ * σ) = 2 * √(12 * ℓ) / ρ := by simp only [b]; field_simp
          simp only [δ, noiseCost, h1]
          ring
  change _ ≤ ∫ z, (z.1 (J z) - m) ∂R
  linarith

/-- The same with a floor for the best answer: the one with most wins is on average at least `√(log |W|) / 30 - noiseCost ρ |S|` standard deviations above the mean. -/
public theorem champion_labelled_ge [Nonempty ι] {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (hl : BradleyTerry QU (ρ * √v) label)
    (he : e.Injective) (hS2 : 2 ≤ S.card) {W : Finset ι} (hW : W.Nonempty) (hWS : W ⊆ S) :
    √(v * Real.log W.card) / 30 - noiseCost ρ S.card * √v ≤
      ∫ z, (z.1 (champion e S (labelled (pairsOf e S) label z) W) - m) ∂(Measure.pi fun _ => gaussianReal m v).prod QU := by
  refine (sub_le_sub_right ?_ _).trans (champion_loss_le hv hρ hl he hS2 hW hWS)
  have h3 := integral_fun_fst (μ := Measure.pi fun _ : ι => gaussianReal m v) (ν := QU) (fun r => W.sup' hW r - m)
  rw [probReal_univ, one_smul] at h3
  rw [h3]; exact best_of_ge m hv hW

end Loss

section Pair

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {U : Type v} [MeasurableSpace U] {QU : Measure U} [IsProbabilityMeasure QU]
  {label : (ι → ℝ) × U → ι × ι → Bool} {e : ι → ℕ} {S : Finset ι}

/-- The better one of two answers of `W`, after the label of their pair. -/
private noncomputable def better [Nonempty ι] (e : ι → ℕ) (T : ι × ι → Bool) (W : Finset ι) : ι :=
  if h : ∃ a ∈ W, ∃ b ∈ W, a ≠ b then if beats e T h.choose h.choose_spec.2.choose then h.choose else h.choose_spec.2.choose
  else if h : W.Nonempty then h.choose else Classical.arbitrary ι

omit [Fintype ι] in
private theorem better_mem [Nonempty ι] (e : ι → ℕ) (T : ι × ι → Bool) {W : Finset ι} (h : W.Nonempty) : better e T W ∈ W := by
  rw [better]
  split_ifs with h1 h2
  · exact h1.choose_spec.1
  · exact h1.choose_spec.2.choose_spec.1
  · exact h.choose_spec

/-- Two answers: following their one label already helps. -/
private theorem better_ge [Nonempty ι] {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (hl : BradleyTerry QU (ρ * √v) label)
    (he : e.Injective) {W : Finset ι} (hW : 2 ≤ W.card) (hWS : W ⊆ S) :
    (Real.sigmoid (1 / ρ) - 1 / 2) / 40 * √v ≤
      ∫ z, (z.1 (better e (labelled (pairsOf e S) label z) W) - m) ∂(Measure.pi fun _ => gaussianReal m v).prod QU := by
  have hex : ∃ a ∈ W, ∃ b ∈ W, a ≠ b := by
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.1 (by omega : 1 < W.card)
    exact ⟨a, ha, b, hb, hab⟩
  set a := hex.choose with hadef
  set b := hex.choose_spec.2.choose with hbdef
  have ha : a ∈ S := hWS hex.choose_spec.1
  have hb : b ∈ S := hWS hex.choose_spec.2.choose_spec.1
  have hab : a ≠ b := hex.choose_spec.2.choose_spec.2
  set P := Measure.pi fun _ : ι => gaussianReal m v
  set σ := √(v : ℝ)
  have hσ : 0 < σ := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  have hd : Measurable (labelled (pairsOf e S) label) := measurable_labelled _ hl.measurable
  let F : (ι → ℝ) × U → ℝ := fun z => if beats e (labelled (pairsOf e S) label z) a b then 1 else 0
  have hFm : Measurable F := (measurable_of_countable fun T : ι × ι → Bool => if beats e T a b then (1 : ℝ) else 0).comp hd
  have hform : ∀ z, z.1 (better e (labelled (pairsOf e S) label z) W) - m = (z.1 b - m) + F z * (z.1 a - z.1 b) := by
    intro z
    rw [better, dif_pos hex]
    change z.1 (if beats e (labelled (pairsOf e S) label z) a b then a else b) - m = _
    simp only [F]
    split_ifs <;> ring
  have hR : ∀ i, Integrable (fun z : (ι → ℝ) × U => z.1 i - m) (P.prod QU) := fun i => integrable_reward (P := fun _ => gaussianReal m v) (fun _ => integrable_normal m v) i
  have hR0 : ∀ i, ∫ z : (ι → ℝ) × U, (z.1 i - m) ∂P.prod QU = 0 := fun i => integral_reward (P := fun _ => gaussianReal m v) (fun _ => mean_normal m v) i
  have hD : Integrable (fun z : (ι → ℝ) × U => z.1 a - z.1 b) (P.prod QU) := ((hR a).sub (hR b)).congr (.of_forall fun z => by simp)
  have hD0 : ∫ z : (ι → ℝ) × U, (z.1 a - z.1 b) ∂P.prod QU = 0 := by
    have := integral_sub (hR a) (hR b)
    rw [hR0, hR0, sub_zero] at this
    rw [← this]; congr 1; ext z; ring
  have hFD : Integrable (fun z => F z * (z.1 a - z.1 b)) (P.prod QU) :=
    Integrable.bdd_mul (c := 1) hD hFm.aestronglyMeasurable (.of_forall fun z => by simp only [F]; split_ifs <;> simp)
  simp only [hform]
  rw [integral_add (hR b) hFD, hR0, zero_add, integral_prod _ hFD]
  have hD' : Integrable (fun r : ι → ℝ => r a - r b) P ∧ ∫ r, (r a - r b) ∂P = 0 := by
    have h1 : Integrable (fun r : ι → ℝ => r a - r b) P := by
      have := hD.integral_prod_left
      refine this.congr (.of_forall fun r => ?_)
      simp
    refine ⟨h1, ?_⟩
    rw [integral_prod _ hD] at hD0
    simpa using hD0
  have hinner : ∀ r : ι → ℝ, ∫ u, F (r, u) * (r a - r b) ∂QU = Real.sigmoid ((r a - r b) / (ρ * σ)) * (r a - r b) := by
    intro r
    rw [integral_mul_const]
    congr 1
    rw [← integral_score hl r he hab]
    exact integral_congr_ae (.of_forall fun u => beats_labelled he (r, u) ha hb hab)
  simp only [hinner]
  set g := Real.sigmoid (1 / ρ) - 1 / 2
  have hg : 0 < g := by
    have h1 := Real.sigmoid_strictMono (show (0 : ℝ) < 1 / ρ by positivity)
    rw [Real.sigmoid_zero] at h1
    simp only [g]; linarith
  let G : Set (ι → ℝ) := (({a, b} : Finset ι) : Set ι).pi (fun i => if i = a then {r | 1 * σ ≤ r - m} else {r | r - m ≤ 0})
  have hGm : MeasurableSet G := MeasurableSet.pi (Finset.countable_toSet _) fun i _ => by
    split_ifs <;> exact measurableSet_le (by fun_prop) (by fun_prop)
  have hG : 1 / 40 ≤ P.real G := by
    have h1 : P.real G = (gaussianReal m v).real {r | 1 * σ ≤ r - m} * (gaussianReal m v).real {r | r - m ≤ 0} := by
      rw [measureReal_def, Measure.pi_pi_finset, Finset.prod_pair hab, if_pos rfl, if_neg hab.symm, ENNReal.toReal_mul]; rfl
    have h2 := gaussian_tail_ge m hv (zero_le_one' ℝ)
    have h3 := half_le m v
    have h4 : (1 : ℝ) / 20 ≤ Real.exp (-(1 + 1) ^ 2 / 2) / √(2 * Real.pi) := by
      have h5 : √(2 * Real.pi) ≤ 2.51 := by
        rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_lt_d2]
      have h6 : (1 : ℝ) / 7.4 ≤ Real.exp (-(1 + 1) ^ 2 / 2) := by
        have h7 : Real.exp (-(1 + 1) ^ 2 / 2) = (Real.exp 1 ^ 2)⁻¹ := by rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
        rw [h7, one_div]
        refine inv_anti₀ (by positivity) ?_
        have h8 := Real.exp_one_lt_d9
        have h9 := Real.exp_pos 1
        nlinarith
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    rw [h1]
    nlinarith
  have hpt : ∀ r : ι → ℝ, 1 / 2 * (r a - r b) + G.indicator (fun _ => g * σ) r ≤ Real.sigmoid ((r a - r b) / (ρ * σ)) * (r a - r b) := by
    intro r
    set D := r a - r b
    by_cases hr : r ∈ G
    · rw [indicator_of_mem hr]
      have h1 : 1 * σ ≤ r a - m := by simpa using hr a (by simp)
      have h2 : r b - m ≤ 0 := by simpa [hab.symm] using hr b (by simp)
      have h3 : σ ≤ D := by simp only [D]; linarith
      have h4 : Real.sigmoid (1 / ρ) ≤ Real.sigmoid (D / (ρ * σ)) := by
        refine Real.sigmoid_le ?_
        rw [div_le_div_iff₀ hρ (by positivity)]; nlinarith
      have h5 : g * σ ≤ (Real.sigmoid (D / (ρ * σ)) - 1 / 2) * D := by
        refine mul_le_mul (by simp only [g]; linarith) h3 hσ.le ?_
        simp only [g] at hg; linarith
      linarith
    · rw [indicator_of_notMem hr, add_zero]
      rcases le_total 0 D with h | h
      · have h1 := Real.sigmoid_le (show 0 ≤ D / (ρ * σ) by positivity)
        rw [Real.sigmoid_zero] at h1
        nlinarith
      · have h1 := Real.sigmoid_le (show D / (ρ * σ) ≤ 0 from div_nonpos_of_nonpos_of_nonneg h (by positivity))
        rw [Real.sigmoid_zero] at h1
        nlinarith
  have hint : Integrable (fun r : ι → ℝ => Real.sigmoid ((r a - r b) / (ρ * σ)) * (r a - r b)) P := by
    refine Integrable.bdd_mul (c := 1) hD'.1 (continuous_sigmoid.measurable.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun r => ?_)
    rw [Real.norm_of_nonneg (Real.sigmoid_nonneg _)]; exact Real.sigmoid_le_one _
  have h1 := integral_mono ((hD'.1.const_mul (1 / 2)).add ((integrable_const (g * σ)).indicator hGm)) hint hpt
  simp only [Pi.add_apply] at h1
  rw [integral_add (hD'.1.const_mul (1 / 2)) ((integrable_const (g * σ)).indicator hGm), integral_const_mul, hD'.2, mul_zero, zero_add,
    integral_indicator_const _ hGm, smul_eq_mul] at h1
  refine le_trans ?_ h1
  calc _ = 1 / 40 * (g * σ) := by ring
    _ ≤ _ := by gcongr

end Pair

section Comparisons

/-- **The limit for noisy comparisons is reached, up to a constant factor** that depends only on the width of the noise, `ρ` standard deviations of the rewards. The policy
is best against a metric computed from the noisy labels of at most `M` pairs. -/
public theorem reached_by_noisy_comparisons {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [MeasurableSpace (Option ι)] [DiscreteMeasurableSpace (Option ι)]
      [MeasurableSpace (Finset ι)] [DiscreteMeasurableSpace (Finset ι)] (U : Type v) [MeasurableSpace U]
      (QU : Measure U) [IsProbabilityMeasure QU] (QA : Measure (Finset ι)) [IsProbabilityMeasure QA] (m : ℝ) (v : ℝ≥0) (p : ℝ) (M : ℕ)
      (label : (ι → ℝ) × U → ι × ι → Bool) (hl : BradleyTerry QU (ρ * √v) label), v ≠ 0 → 0 ≤ p → p ≤ 1 →
      (∀ i, QA.real {A | i ∈ A} = p) → (∀ i j, i ≠ j → QA.real {A | i ∈ A ∧ j ∈ A} ≤ p ^ 2) →
      Nat.sqrt (2 * M) ≤ Fintype.card ι → 4 ≤ p * √(2 * M) →
      ∃ E : Finset (ι × ι), E.card ≤ M ∧ ∃ base : Finset ι → PMF (Option ι), Admissible base ∧
        ∃ metric : (ι × ι → Bool) → ι → ℝ, ∀ K : ℝ, 0 ≤ K →
          (∃ f, IsBest (fun _ => gaussianReal m v) QU QA m (labelled E label) (measurable_labelled E hl.measurable) metric base K f) ∧
          ∀ f, IsBest (fun _ => gaussianReal m v) QU QA m (labelled E label) (measurable_labelled E hl.measurable) metric base K f →
            c * √(v * min K (Real.log (p * √(2 * M)))) ≤
              gain (fun _ => gaussianReal m v) (QU.prod QA) m (informed (labelled E label) (measurable_labelled E hl.measurable) f) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((tendsto_noiseCost ρ).eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 120 by norm_num)))
  set g := (Real.sigmoid (1 / ρ) - 1 / 2) / 40 with hgdef
  have hg : 0 < g := by
    have h1 := Real.sigmoid_strictMono (show (0 : ℝ) < 1 / ρ by positivity)
    rw [Real.sigmoid_zero] at h1
    simp only [g]; linarith
  set N : ℝ := √(Real.log (max n₀ 3 : ℕ))
  have hN : 0 < N := Real.sqrt_pos.2 (Real.log_pos (by exact_mod_cast (by omega : 1 < max n₀ 3)))
  set c := min (1 / 60) (g / N)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨3 / 14 * c, by positivity, ?_⟩
  intro ι _ _ _ _ _ _ U _ QU _ QA _ m v p M label hl hv hp0 hp1 hA hA2 hn hq
  obtain ⟨S, hS, hSp⟩ := exists_answers (ι := ι) hn hp0 hp1
  have hS3 : (3 : ℝ) ≤ S.card := by
    have : (S.card : ℝ) * p ≤ S.card := mul_le_of_le_one_right (Nat.cast_nonneg _) hp1
    linarith
  have hS2 : 2 ≤ S.card := by exact_mod_cast (by linarith : (2 : ℝ) ≤ S.card)
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have : Nonempty ι := ⟨hSne.choose⟩
  let e : ι → ℕ := fun i => (Fintype.equivFin ι i : ℕ)
  have he : e.Injective := fun i j h => (Fintype.equivFin ι).injective (Fin.ext h)
  refine ⟨pairsOf e S, ?_, blind S, admissible_blind S, learned (fun _ => gaussianReal m v) QU (labelled (pairsOf e S) label),
    fun K hK => ⟨exists_best_policy _ _ _ hK, fun f hf => ?_⟩⟩
  · have h1 := card_pairsOf_le e S
    have h2 := Nat.sqrt_le' (2 * M)
    rw [hS] at h1; omega
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  have hfin : ∀ pick : (ι × ι → Bool) → Finset ι → ι, (∀ t W, W.Nonempty → pick t W ∈ W) →
      (∀ W ⊆ S, 2 ≤ W.card → c * √v * √(Real.log W.card) ≤
        ∫ z, (z.1 (pick (labelled (pairsOf e S) label z) W) - m) ∂(Measure.pi fun _ => gaussianReal m v).prod QU) →
      3 / 14 * c * √(v * min K (Real.log (p * √(2 * M)))) ≤
        gain (fun _ => gaussianReal m v) (QU.prod QA) m (informed (labelled (pairsOf e S) label) (measurable_labelled _ hl.measurable) f) := by
    intro pick hpick hV
    refine le_trans (le_of_eq ?_) (best_ge_of_pick (measurable_labelled _ hl.measurable) (fun _ => integrable_normal m v)
      (fun _ => mean_normal m v) hp0 hA hA2 hq hSp hpick (c := c * √v) (by positivity) hV hK hf)
    rw [Real.sqrt_mul (NNReal.coe_nonneg v)]; ring
  have hl2 : (1 : ℝ) / 2 ≤ √(Real.log 2) := by
    rw [Real.le_sqrt' (by norm_num)]; linarith [Real.log_two_gt_d9]
  rcases le_or_gt n₀ S.card with h | h
  · refine hfin (champion e S) (fun t W hW => champion_mem _ _ _ hW) fun W hW hW2 => ?_
    have hWne : W.Nonempty := Finset.card_pos.1 (by omega)
    refine le_trans ?_ (champion_labelled_ge hv hρ hl he hS2 hWne hW)
    have h1 : √(Real.log 2) ≤ √(Real.log W.card) := Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by exact_mod_cast hW2))
    have h2 := hn₀ _ h
    rw [Real.sqrt_mul (NNReal.coe_nonneg v)]
    have h3 : c ≤ 1 / 60 := min_le_left _ _
    have h4 : c * √v * √(Real.log W.card) ≤ 1 / 60 * √v * √(Real.log W.card) := by gcongr
    have h5 : noiseCost ρ S.card * √v ≤ 1 / 120 * √v := by gcongr
    have h6 : 1 / 2 * √(v : ℝ) ≤ √(Real.log W.card) * √v := by gcongr; linarith
    linarith
  · refine hfin (better e) (fun t W hW => better_mem _ _ hW) fun W hW hW2 => ?_
    refine le_trans ?_ (better_ge hv hρ hl he hW2 hW)
    have h1 : √(Real.log W.card) ≤ N := Real.sqrt_le_sqrt (Real.log_le_log (by exact_mod_cast (by omega : 0 < W.card))
      (by exact_mod_cast ((Finset.card_le_card hW).trans h.le).trans (le_max_left _ _)))
    have h2 : c ≤ g / N := min_le_right _ _
    calc _ ≤ g / N * √v * N := by gcongr
      _ = g * √v := by field_simp
      _ = _ := rfl

end Comparisons

end AISafetyAtlas.Goodhart.FeedbackReachedNoisy

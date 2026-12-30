module

public import AISafetyAtlas.Goodhart.InformedPolicy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# The limit for comparisons is reached

`AISafetyAtlas.Goodhart.FeedbackLimit` bounds what a metric learned from `M` pairwise comparisons can gain. This module shows that some
metric comes within a constant factor of the bound, for every divergence budget `K`, if the share `p` of the admissible answers is fixed and `p * √(2 * M) ≥ 4`. So the bound has the right
form.

* `reached_by_comparisons` -- there are at most `M` pairs, a policy that knows nothing and a metric computed from the true labels of the pairs, such that
  every best policy against the metric within the budget `K` gains at least `√(v * min K (log (p * √(2 * M)))) / 140`. The pairs, the policy and the metric
  are the same for all budgets.
* `gain_informed_le` -- the upper bound for the same policies: `√(2 * v * min K (log (1 + 2 * p * M)))`.
* `best_of_ge` -- the best of `s` normal rewards is at least `√(log s) / 30` standard deviations above the average.

The logarithms of `p * √(2 * M)` and of `1 + 2 * p * M` differ by a factor that is bounded for a fixed `p`. It is not bounded if `p` falls about as fast as
`1 / √M`.

**How it is reached.** Compare all pairs of about `√(2 M)` answers, let the metric be the mean reward of each answer in view of the labels, and start from the policy that draws at random from
the admissible ones among the compared answers. More pressure than `log (p * √(2 * M))` is not needed to get this far. The start matters: a policy that spreads over many answers that
nobody compared needs much more pressure to reach the good ones, and for it the lower bound can be false. The two bounds are too far apart to say how many comparisons a given
pressure needs.

## Scope

The set of answers is finite, the rewards are independent and normal with one mean `m` and one variance `v`, and `n ≥ √(2 M)` (rounded down). Each answer is
admissible with the chance `p`; two answers together with a chance of at most `p ^ 2`, which independence implies. `p * √(2 * M) ≥ 4`. The constant `1 / 140` is not
optimized. The metric is the best one that the labels allow; a metric fitted in another way may gain less, or do harm.
`AISafetyAtlas.Goodhart.FeedbackReachedNoisy` treats labels with noise.

## Provenance

A. Aouad, A. El Gadarri and V. F. Farias, *Revisiting scaling laws for reward optimization*, arXiv:2609.38526v1, 2026, Theorem 2, equation (4), proof in
Appendix A.2. The construction is theirs: label all pairs of about `√(2 M)` answers, take the best of a random subset of the admissible ones, and for a small budget
prefer the better one of two with a small bias. Here the constant is explicit, pairs, policy and metric do not depend on `K`, and independence of the admissible
answers is weakened to a bound for two of them. Their Corollary 4, with the sharp constant in the limit, is not here. No novelty is claimed.
-/

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace AISafetyAtlas.Goodhart.FeedbackReached

open FeedbackLimit InformedPolicy

universe u v w

section Normal

/-- A normal reward is at least `a` standard deviations above its mean with at least this chance. -/
public theorem gaussian_tail_ge (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-(a + 1) ^ 2 / 2) / √(2 * Real.pi) ≤ (gaussianReal m v).real {r | a * √v ≤ r - m} := by
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  have hsq : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.2
  have hsub : Icc (m + a * √v) (m + (a + 1) * √v) ⊆ {r | a * √v ≤ r - m} := fun r hr => by
    simp only [mem_ofPred_eq]; linarith [hr.1]
  refine le_trans ?_ (measureReal_mono hsub)
  rw [measureReal_def, gaussianReal_apply_eq_integral m hv, ENNReal.toReal_ofReal
    (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]
  have hlow : ∀ r ∈ Icc (m + a * √v) (m + (a + 1) * √v),
      Real.exp (-(a + 1) ^ 2 / 2) / √(2 * Real.pi) / √v ≤ gaussianPDFReal m v r := by
    intro r hr
    have h1 : 0 ≤ r - m := by nlinarith [hr.1, mul_nonneg ha hs.le]
    have h2 : r - m ≤ (a + 1) * √v := by linarith [hr.2]
    have h3 : (r - m) ^ 2 ≤ (a + 1) ^ 2 * v := by
      rw [← hsq, ← mul_pow]; exact pow_le_pow_left₀ h1 h2 2
    rw [gaussianPDFReal, Real.sqrt_mul (by positivity) (v : ℝ), mul_inv, div_div, div_eq_mul_inv,
      mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have := setIntegral_mono_on (μ := volume) (s := Icc (m + a * √v) (m + (a + 1) * √v))
    (integrableOn_const (by simp) ) (integrable_gaussianPDFReal m v).integrableOn measurableSet_Icc hlow
  refine le_trans (le_of_eq ?_) this
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by nlinarith)]
  field_simp
  ring

/-- A normal reward is at most average with a chance of at least one half. -/
public theorem half_le (m : ℝ) (v : ℝ≥0) : 1 / 2 ≤ (gaussianReal m v).real {r | r - m ≤ 0} := by
  have hmap : (gaussianReal m v).map (fun r => 2 * m - r) = gaussianReal m v := by
    rw [gaussianReal_map_const_sub]; ring_nf
  have h1 : (gaussianReal m v).real {r | r - m ≤ 0} = (gaussianReal m v).real {r | 0 ≤ r - m} := by
    conv_lhs => rw [← hmap]
    rw [map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))]
    congr 1; ext r
    simp only [mem_preimage, mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have h2 : (gaussianReal m v).real ({r | r - m ≤ 0} ∪ {r | 0 ≤ r - m}) = 1 := by
    rw [show {r | r - m ≤ 0} ∪ {r | 0 ≤ r - m} = univ from eq_univ_of_forall fun r => le_total (r - m) 0]; simp
  have h3 := measureReal_union_le (μ := gaussianReal m v) {r | r - m ≤ 0} {r | 0 ≤ r - m}
  linarith

variable {ι : Type u} [Fintype ι]

/-- **The best of `s` answers.** The best of `s` independent normal rewards is on average at least `√(log s) / 30` standard
deviations above the mean. -/
public theorem best_of_ge (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {W : Finset ι} (hW : W.Nonempty) :
    √(v * Real.log W.card) / 30 ≤ ∫ r, (W.sup' hW r - m) ∂Measure.pi fun _ : ι => gaussianReal m v := by
  classical
  set P := Measure.pi fun _ : ι => gaussianReal m v with hPdef
  obtain ⟨i₀, hi₀⟩ := id hW
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  have hmp : ∀ i, MeasurePreserving (fun r : ι → ℝ => r i) P (gaussianReal m v) := fun i =>
    measurePreserving_eval (fun _ : ι => gaussianReal m v) i
  have hint0 : Integrable (fun r : ℝ => r - m) (gaussianReal m v) :=
    ((memLp_id_gaussianReal (μ := m) (v := v) 1).integrable le_rfl).sub (integrable_const m)
  have hint1 : ∀ i, Integrable (fun r : ι → ℝ => r i - m) P := fun i =>
    (hmp i).integrable_comp_of_integrable hint0
  have hzero : ∫ r, (r i₀ - m) ∂P = 0 := by
    have h1 : ∫ r, (r - m) ∂gaussianReal m v = 0 := by
      have h2 := integral_sub ((memLp_id_gaussianReal (μ := m) (v := v) 1).integrable le_rfl) (integrable_const m)
      simp only [id] at h2
      rw [h2, integral_id_gaussianReal]; simp
    rw [← h1, ← (hmp i₀).map_eq, integral_map (hmp i₀).measurable.aemeasurable (by fun_prop)]
  have hsup : Integrable (fun r : ι → ℝ => W.sup' hW r - m) P := by
    refine Integrable.mono' (integrable_finsetSum W fun i _ => (hint1 i).abs) ?_ (.of_forall fun r => ?_)
    · have h := Finset.measurable_sup' hW (f := fun (i : ι) (r : ι → ℝ) => r i) fun i _ => measurable_pi_apply i
      have h2 : (fun r : ι → ℝ => W.sup' hW r) = W.sup' hW fun (i : ι) (r : ι → ℝ) => r i := by ext r; simp [Finset.sup'_apply]
      rw [← h2] at h
      exact (h.sub_const m).aestronglyMeasurable
    · obtain ⟨j, hj, he⟩ := W.exists_mem_eq_sup' hW r
      rw [he, Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun i => |r i - m|) (fun i _ => abs_nonneg _) hj
  have hdiff : ∫ r, (W.sup' hW r - m) ∂P = ∫ r, (W.sup' hW r - r i₀) ∂P := by
    have := integral_sub hsup (hint1 i₀)
    rw [hzero, sub_zero] at this
    rw [← this]; congr 1; ext r; ring
  rw [hdiff]
  have hX0 : ∀ r : ι → ℝ, 0 ≤ W.sup' hW r - r i₀ := fun r => sub_nonneg.2 (Finset.le_sup' r hi₀)
  rcases (Nat.succ_le_of_lt hW.card_pos).eq_or_lt with h1 | h1
  · rw [← h1]; simp only [Nat.succ_eq_add_one, zero_add, Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero, zero_div]
    exact integral_nonneg hX0
  set s := W.card
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast h1
  have hlog : 0 < Real.log s := Real.log_pos (by linarith)
  set a := √(Real.log s) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = Real.log s := Real.sq_sqrt hlog.le
  set low : Set ℝ := {r | r - m ≤ 0}
  set small : Set ℝ := {r | r - m < a * √v}
  have hlowm : MeasurableSet low := measurableSet_le (by fun_prop) (by fun_prop)
  have hsmallm : MeasurableSet small := measurableSet_lt (by fun_prop) (by fun_prop)
  set G : Set (ι → ℝ) := (({i₀} : Finset ι) : Set ι).pi (fun _ => low)
  set H : Set (ι → ℝ) := ((W : Finset ι) : Set ι).pi (fun i => if i = i₀ then low else small)
  have hHm : MeasurableSet H := MeasurableSet.pi W.countable_toSet fun i _ => by split_ifs <;> assumption
  have hGm : MeasurableSet G := MeasurableSet.pi (Finset.countable_toSet _) fun i _ => hlowm
  have hHG : H ⊆ G := fun r hr i hi => by
    have hi' : i = i₀ := by simpa using hi
    subst hi'
    simpa using hr i hi₀
  have hPG : P.real G = (gaussianReal m v).real low := by
    rw [measureReal_def, hPdef, Measure.pi_pi_finset]; simp [measureReal_def]
  have hPH : P.real H = (gaussianReal m v).real low * (gaussianReal m v).real small ^ (s - 1) := by
    rw [measureReal_def, hPdef, Measure.pi_pi_finset, ← Finset.mul_prod_erase W _ hi₀, if_pos rfl,
      Finset.prod_congr rfl (fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]), Finset.prod_const, Finset.card_erase_of_mem hi₀,
      ENNReal.toReal_mul, ENNReal.toReal_pow]; rfl
  have hτ : (gaussianReal m v).real small ≤ Real.exp (-(1 / (7 * s))) := by
    have h2 := gaussian_tail_ge m hv ha0
    have h3 : (gaussianReal m v).real small = 1 - (gaussianReal m v).real {r | a * √v ≤ r - m} := by
      rw [← probReal_compl_eq_one_sub (measurableSet_le (by fun_prop) (by fun_prop))]
      congr 1; ext r; simp [small]
    have h4 : 1 / (7 * s) ≤ Real.exp (-(a + 1) ^ 2 / 2) / √(2 * Real.pi) := by
      have h5 : Real.exp (-(1 + Real.log s)) ≤ Real.exp (-(a + 1) ^ 2 / 2) :=
        Real.exp_le_exp.2 (by nlinarith [sq_nonneg (a - 1)])
      have h6 : Real.exp (-(1 + Real.log s)) = 1 / (Real.exp 1 * s) := by
        rw [Real.exp_neg, Real.exp_add, Real.exp_log (by linarith)]; simp
      have h7 : √(2 * Real.pi) ≤ 2.51 := by
        rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_lt_d2]
      have h8 : 0 < √(2 * Real.pi) := by positivity
      rw [le_div_iff₀ h8]
      refine le_trans ?_ h5
      rw [h6, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      have h9 := Real.exp_one_lt_d9
      have h10 : √(2 * Real.pi) * Real.exp 1 ≤ 7 := by
        calc √(2 * Real.pi) * Real.exp 1 ≤ (2.51 : ℝ) * 2.7182818286 := by gcongr
          _ ≤ 7 := by norm_num
      nlinarith
    have h11 := Real.add_one_le_exp (-(1 / (7 * (s : ℝ))))
    linarith
  have hpow : (gaussianReal m v).real small ^ (s - 1) ≤ 14 / 15 := by
    calc _ ≤ Real.exp (-(1 / (7 * s))) ^ (s - 1) := pow_le_pow_left₀ measureReal_nonneg hτ _
      _ = Real.exp (-((s - 1) / (7 * s))) := by
        rw [← Real.exp_nat_mul, Nat.cast_sub h1.le]; congr 1; push_cast; ring
      _ ≤ Real.exp (-(1 / 14)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      _ ≤ 14 / 15 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_le_exp (1 / 14 : ℝ)]
  have hGH : 1 / 30 ≤ P.real (G \ H) := by
    rw [measureReal_sdiff hHG hHm, hPG, hPH]
    nlinarith [half_le m v]
  have hpt : ∀ r : ι → ℝ, (G \ H).indicator (fun _ => a * √v) r ≤ W.sup' hW r - r i₀ := by
    intro r
    by_cases hr : r ∈ G \ H
    · rw [indicator_of_mem hr]
      have h2 : r i₀ - m ≤ 0 := hr.1 i₀ (by simp)
      obtain ⟨i, hi, h3⟩ : ∃ i ∈ W, a * √v ≤ r i - m := by
        by_contra hc
        push Not at hc
        refine hr.2 fun i hi => ?_
        dsimp only
        split_ifs with h
        · rw [h]; exact h2
        · exact hc i hi
      linarith [Finset.le_sup' r hi]
    · rw [indicator_of_notMem hr]; exact hX0 r
  have hint2 : Integrable (fun r : ι → ℝ => W.sup' hW r - r i₀) P := by
    refine (hsup.sub (hint1 i₀)).congr (.of_forall fun r => ?_)
    simp
  calc √(v * Real.log s) / 30 = a * √v * (1 / 30) := by rw [Real.sqrt_mul (NNReal.coe_nonneg v)]; ring
    _ ≤ a * √v * P.real (G \ H) := by gcongr
    _ = ∫ r, (G \ H).indicator (fun _ => a * √v) r ∂P := by
      rw [integral_indicator_const _ (hGm.diff hHm), smul_eq_mul, mul_comm]
    _ ≤ _ := integral_mono ((integrable_const _).indicator (hGm.diff hHm)) hint2 hpt
end Normal

section Budget

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Option ι)]
  [DiscreteMeasurableSpace (Option ι)] [MeasurableSpace (Finset ι)] [DiscreteMeasurableSpace (Finset ι)]
  {U : Type v} [MeasurableSpace U] {τ : Type w} [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
  {P : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)] {QU : Measure U} [IsProbabilityMeasure QU]
  {QA : Measure (Finset ι)} [IsProbabilityMeasure QA] {m : ℝ} {data : (ι → ℝ) × U → τ}

/-- For every budget there is a number of answers `s` to choose among and a share `a` of informed choice that respect it. -/
private theorem exists_size {K x q : ℝ} (hK : 0 ≤ K) (hq : 4 ≤ q) (hx : q - 1 ≤ x) :
    ∃ s : ℕ, ∃ a : ℝ≥0, 2 ≤ s ∧ a ≤ 1 ∧ (s : ℝ) < x / 2 + 1 ∧ (a = 1 ∧ Real.log s ≤ K ∨ s = 2 ∧ (a : ℝ) ^ 2 ≤ K) ∧
      √(min K (Real.log q)) / 2 ≤ a * √(Real.log s) := by
  have hl2 : (1 : ℝ) / 4 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rcases le_or_gt (Real.log 2) K with h | h
  · have hexp : (2 : ℝ) ≤ Real.exp K := by rwa [← Real.log_le_iff_le_exp (by norm_num)]
    have h1 : 2 ≤ ⌊Real.exp K⌋₊ := Nat.le_floor (by exact_mod_cast hexp)
    have h2 : 2 ≤ ⌈x / 2⌉₊ := Nat.lt_ceil.2 (by push_cast; linarith)
    refine ⟨min ⌈x / 2⌉₊ ⌊Real.exp K⌋₊, 1, le_min h2 h1, le_rfl, ?_, .inl ⟨rfl, ?_⟩, ?_⟩
    · exact (Nat.cast_le.2 (min_le_left _ _)).trans_lt (Nat.ceil_lt_add_one (by linarith))
    · rw [Real.log_le_iff_le_exp (by exact_mod_cast (Nat.zero_lt_two.trans_le (le_min h2 h1)))]
      exact (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (Real.exp_pos K).le)
    · have hkey : min K (Real.log q) ≤ 4 * Real.log (min ⌈x / 2⌉₊ ⌊Real.exp K⌋₊ : ℕ) := by
        rcases min_choice ⌈x / 2⌉₊ ⌊Real.exp K⌋₊ with hc | hc <;> rw [hc]
        · refine (min_le_right _ _).trans ?_
          have h3 : (2 : ℝ) ≤ ⌈x / 2⌉₊ := by exact_mod_cast h2
          have h4 : x / 2 ≤ (⌈x / 2⌉₊ : ℝ) := Nat.le_ceil _
          have h5 : q ≤ (⌈x / 2⌉₊ : ℝ) ^ 4 := by
            have h6 : q - 1 ≤ (⌈x / 2⌉₊ : ℝ) ^ 2 := by nlinarith
            nlinarith
          calc _ ≤ Real.log ((⌈x / 2⌉₊ : ℝ) ^ 4) := Real.log_le_log (by linarith) h5
            _ = _ := by rw [Real.log_pow]; norm_num
        · refine (min_le_left _ _).trans ?_
          have h3 : (2 : ℝ) ≤ ⌊Real.exp K⌋₊ := by exact_mod_cast h1
          have h4 : Real.exp K - 1 < ⌊Real.exp K⌋₊ := Nat.sub_one_lt_floor _
          have h5 : Real.exp K ≤ (⌊Real.exp K⌋₊ : ℝ) ^ 4 := by
            have h6 : Real.exp K ≤ (⌊Real.exp K⌋₊ : ℝ) ^ 2 := by nlinarith
            nlinarith
          have h7 := Real.log_le_log (Real.exp_pos K) h5
          rw [Real.log_exp, Real.log_pow] at h7
          exact_mod_cast h7
      rw [NNReal.coe_one, one_mul, div_le_iff₀ (by norm_num)]
      calc _ ≤ √(4 * Real.log (min ⌈x / 2⌉₊ ⌊Real.exp K⌋₊ : ℕ)) := Real.sqrt_le_sqrt hkey
        _ = _ := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  · have hK1 : K ≤ 1 := by linarith [Real.log_two_lt_d9]
    refine ⟨2, ⟨√K, Real.sqrt_nonneg _⟩, le_rfl, ?_, by push_cast; linarith, .inr ⟨rfl, ?_⟩, ?_⟩
    · exact_mod_cast Real.sqrt_le_one.2 hK1
    · exact (Real.sq_sqrt hK).le
    · have h1 : (1 : ℝ) / 2 ≤ √(Real.log 2) := by
        rw [Real.le_sqrt' (by norm_num)]; linarith
      have h2 := Real.sqrt_le_sqrt (min_le_left K (Real.log q))
      have h3 := Real.sqrt_nonneg K
      push_cast
      change _ ≤ √K * _
      nlinarith

/-- **What the best policy gains.** Suppose that `pick` finds in every set `W` of at least two answers of `S`, from the data, one that is worth at
least `c * √(log |W|)` above the average. If `q - 1` answers of `S` are admissible on average, with `4 ≤ q`, then for every budget `K` the best policy against the
mean rewards in view of the data gains at least `(3 / 14) * c * √(min K (log q))`. -/
public theorem best_ge_of_pick (hd : Measurable data) (hP : ∀ i, Integrable (fun r => r - m) (P i))
    (h0 : ∀ i, ∫ r, (r - m) ∂P i = 0) {p : ℝ} (hp0 : 0 ≤ p) (hA : ∀ i, QA.real {A | i ∈ A} = p)
    (hA2 : ∀ i j, i ≠ j → QA.real {A | i ∈ A ∧ j ∈ A} ≤ p ^ 2) {S : Finset ι} {q : ℝ} (hq : 4 ≤ q) (hS : q - 1 ≤ S.card * p)
    {pick : τ → Finset ι → ι} (hpick : ∀ t W, W.Nonempty → pick t W ∈ W) {c : ℝ} (hc : 0 ≤ c)
    (hV : ∀ W ⊆ S, 2 ≤ W.card → c * √(Real.log W.card) ≤ ∫ z, (z.1 (pick (data z) W) - m) ∂(Measure.pi P).prod QU)
    {K : ℝ} (hK : 0 ≤ K) {f : τ → Finset ι → PMF (Option ι)}
    (hf : IsBest P QU QA m data hd (learned P QU data) (blind S) K f) :
    3 / 14 * c * √(min K (Real.log q)) ≤ gain P (QU.prod QA) m (informed data hd f) := by
  obtain ⟨s, a, hs, ha, hsx, hsK, hval⟩ := exists_size hK hq hS
  obtain ⟨g, hg1, hg2⟩ := exists_informed (QA := QA) hd hP h0 (S := S) (s := s) (by omega) ha hpick (V := c * √(Real.log s))
    (fun W hW hWs => by rw [← hWs]; exact hV W hW (by omega)) hsK
  have hwithin : ∫⁻ x, klDiv (informed data hd g x) (informed data hd (fun _ => blind S) x) ∂world P (QU.prod QA) ≤ ENNReal.ofReal K := by
    calc _ ≤ ∫⁻ _, ENNReal.ofReal K ∂world P (QU.prod QA) := lintegral_mono fun x => hg1 _ _
      _ = _ := by simp
  have hbest := hf.best g hwithin
  rw [promised_learned hd hP, promised_learned hd hP] at hbest
  refine le_trans (le_trans ?_ hg2) hbest
  have hcount := admissible_ge hp0 hA hA2 S
  have h1 : (3 : ℝ) / 7 ≤ S.card * p / (S.card * p + 4) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have h2 : QA.real {A | S.card * p / 2 ≤ ((A ∩ S).card : ℝ)} ≤ QA.real {A | s ≤ (A ∩ S).card} := by
    refine measureReal_mono fun A hA => ?_
    have h3 : (s : ℝ) < (A ∩ S).card + 1 := by
      have : S.card * p / 2 ≤ ((A ∩ S).card : ℝ) := hA
      linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h3)
  have h3 : 3 / 7 ≤ QA.real {A | s ≤ (A ∩ S).card} := (h1.trans hcount).trans h2
  have h4 : 0 ≤ √(min K (Real.log q)) := Real.sqrt_nonneg _
  calc _ = c * (√(min K (Real.log q)) / 2) * (3 / 7) := by ring
    _ ≤ c * (a * √(Real.log s)) * QA.real {A | s ≤ (A ∩ S).card} := by gcongr
    _ = _ := by ring

end Budget

section Pairs

variable {ι : Type u}

/-- Each pair of the set `S` once, the answer with the smaller number first. -/
@[expose] public def pairsOf (e : ι → ℕ) (S : Finset ι) : Finset (ι × ι) := (S ×ˢ S).filter fun q => e q.1 < e q.2

public theorem card_pairsOf_le (e : ι → ℕ) (S : Finset ι) : 2 * (pairsOf e S).card ≤ S.card ^ 2 := by
  have h1 : Disjoint (pairsOf e S) ((pairsOf e S).map ⟨Prod.swap, Prod.swap_injective⟩) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [pairsOf, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk] at hq hq'
    obtain ⟨x, ⟨-, hx⟩, rfl⟩ := hq'
    exact absurd hq.2 (not_lt.2 hx.le)
  have h2 : (pairsOf e S).disjUnion _ h1 ⊆ S ×ˢ S := by
    intro q hq
    simp only [pairsOf, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_filter, Finset.mem_product, Function.Embedding.coeFn_mk] at hq ⊢
    rcases hq with hq | ⟨x, hx, rfl⟩
    · exact hq.1
    · exact ⟨hx.1.2, hx.1.1⟩
  have h3 := Finset.card_le_card h2
  rw [Finset.card_disjUnion, Finset.card_map, Finset.card_product] at h3
  nlinarith

/-- The answer `i` was preferred to `j` in the labels `t`. A label tells whether the first answer of a pair is preferred. -/
@[expose] public def beats (e : ι → ℕ) (t : ι × ι → Bool) (i j : ι) : Prop :=
  e i < e j ∧ t (i, j) = true ∨ e j < e i ∧ t (j, i) = false

public instance (e : ι → ℕ) (t : ι × ι → Bool) (i j : ι) : Decidable (beats e t i j) := by
  unfold beats; infer_instance

/-- How many answers of `S` the answer `i` beats. -/
@[expose] public def wins (e : ι → ℕ) (S : Finset ι) (t : ι × ι → Bool) (i : ι) : ℕ := (S.filter fun j => beats e t i j).card

/-- The answer of `W` with most wins. -/
@[expose] public noncomputable def champion [Nonempty ι] (e : ι → ℕ) (S : Finset ι) (t : ι × ι → Bool) (W : Finset ι) : ι :=
  if h : W.Nonempty then (W.exists_max_image (wins e S t) h).choose else Classical.arbitrary ι

public theorem champion_mem [Nonempty ι] (e : ι → ℕ) (S : Finset ι) (t : ι × ι → Bool) {W : Finset ι} (h : W.Nonempty) :
    champion e S t W ∈ W := by
  rw [champion, dif_pos h]; exact (W.exists_max_image (wins e S t) h).choose_spec.1

public theorem wins_le_champion [Nonempty ι] (e : ι → ℕ) (S : Finset ι) (t : ι × ι → Bool) {W : Finset ι} {i : ι} (hi : i ∈ W) :
    wins e S t i ≤ wins e S t (champion e S t W) := by
  rw [champion, dif_pos ⟨i, hi⟩]; exact (W.exists_max_image (wins e S t) ⟨i, hi⟩).choose_spec.2 i hi

variable [DecidableEq ι]

/-- **Labels without noise**: the first answer of a pair is preferred exactly if its reward is higher. Pairs outside `E` get no label, written `false`. -/
@[expose] public noncomputable def truthful (E : Finset (ι × ι)) (r : ι → ℝ) (q : ι × ι) : Bool := decide (q ∈ E ∧ r q.2 < r q.1)

public theorem measurable_truthful [Countable ι] (E : Finset (ι × ι)) {U : Type v} [MeasurableSpace U] :
    Measurable fun z : (ι → ℝ) × U => truthful E z.1 := by
  refine measurable_pi_lambda _ fun q => ?_
  refine measurable_to_bool ?_
  by_cases h : q ∈ E
  · have h1 : (fun z : (ι → ℝ) × U => truthful E z.1 q) ⁻¹' {true} = {z | z.1 q.2 < z.1 q.1} := by ext z; simp [truthful, h]
    rw [h1]; exact measurableSet_lt (by fun_prop) (by fun_prop)
  · have h1 : (fun z : (ι → ℝ) × U => truthful E z.1 q) ⁻¹' {true} = ∅ := by ext z; simp [truthful, h]
    rw [h1]; exact MeasurableSet.empty

private theorem beats_truthful {e : ι → ℕ} {S : Finset ι} (r : ι → ℝ) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    beats e (truthful (pairsOf e S) r) i j ↔ e i < e j ∧ r j < r i ∨ e j < e i ∧ r j ≤ r i := by
  simp only [beats, truthful, pairsOf, Finset.mem_filter, Finset.mem_product, hi, hj, decide_eq_true_eq, decide_eq_false_iff_not, true_and, and_true, not_and, not_lt]
  constructor
  · rintro (h | h)
    · exact .inl ⟨h.1, h.2.2⟩
    · exact .inr ⟨h.1, h.2 h.1⟩
  · rintro (h | h)
    · exact .inl ⟨h.1, h.1, h.2⟩
    · exact .inr ⟨h.1, fun _ => h.2⟩

/-- Labels without noise depend on the rewards in the pairs only. -/
public theorem truthful_congr {E : Finset (ι × ι)} {x y : ι → ℝ} (h : ∀ e ∈ E, x e.1 = y e.1 ∧ x e.2 = y e.2) :
    truthful E y = truthful E x := by
  funext q
  by_cases hq : q ∈ E
  · simp [truthful, (h q hq).1, (h q hq).2]
  · simp [truthful, hq]

/-- Without noise the answer with most wins is the best one. -/
public theorem champion_truthful [Nonempty ι] {e : ι → ℕ} (he : e.Injective) {S W : Finset ι} (hW : W.Nonempty) (hWS : W ⊆ S) (r : ι → ℝ) :
    r (champion e S (truthful (pairsOf e S) r) W) = W.sup' hW r := by
  set J := champion e S (truthful (pairsOf e S) r) W
  have hJ : J ∈ W := champion_mem _ _ _ hW
  refine le_antisymm (Finset.le_sup' r hJ) (Finset.sup'_le hW r fun i hi => ?_)
  by_contra hlt
  push Not at hlt
  refine absurd (wins_le_champion e S (truthful (pairsOf e S) r) hi) (not_le.2 (Finset.card_lt_card ?_))
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨J, ?_, ?_⟩
    · rw [Finset.mem_filter, beats_truthful r (hWS hi) (hWS hJ)]
      refine ⟨hWS hJ, ?_⟩
      rcases lt_trichotomy (e i) (e J) with h | h | h
      · exact .inl ⟨h, hlt⟩
      · rw [he h] at hlt; exact absurd hlt (lt_irrefl _)
      · exact .inr ⟨h, hlt.le⟩
    · rw [Finset.mem_filter, beats_truthful r (hWS hJ) (hWS hJ)]; simp
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have h1 := (beats_truthful r (hWS hJ) hk.1).1 hk.2
    rw [beats_truthful r (hWS hi) hk.1]
    have h2 : r k ≤ r J := by rcases h1 with h | h; exacts [h.2.le, h.2]
    rcases lt_trichotomy (e i) (e k) with h | h | h
    · exact .inl ⟨h, h2.trans_lt hlt⟩
    · rw [he h] at hlt; exact absurd (h2.trans_lt hlt) (lt_irrefl _)
    · exact .inr ⟨h, (h2.trans_lt hlt).le⟩

end Pairs

/-- A normal reward is worth its mean on average. -/
public theorem mean_normal (m : ℝ) (v : ℝ≥0) : ∫ r, (r - m) ∂gaussianReal m v = 0 := by
  have h2 := integral_sub ((memLp_id_gaussianReal (μ := m) (v := v) 1).integrable le_rfl) (integrable_const m)
  simp only [id] at h2
  rw [h2, integral_id_gaussianReal]; simp

/-- A normal reward has a mean. -/
public theorem integrable_normal (m : ℝ) (v : ℝ≥0) : Integrable (fun r => r - m) (gaussianReal m v) :=
  ((memLp_id_gaussianReal (μ := m) (v := v) 1).integrable le_rfl).sub (integrable_const m)

/-- `√(2 M)` answers are enough, and `q - 1` of them are admissible on average. -/
public theorem exists_answers {ι : Type u} [Fintype ι] {M : ℕ} (hn : Nat.sqrt (2 * M) ≤ Fintype.card ι) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ S : Finset ι, S.card = Nat.sqrt (2 * M) ∧ p * √(2 * M) - 1 ≤ S.card * p := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (by simpa using hn)
  refine ⟨S, hS, ?_⟩
  have h1 : √(2 * M : ℝ) ≤ S.card + 1 := by
    rw [hS, Real.sqrt_le_left (by positivity)]
    have := Nat.lt_succ_sqrt (2 * M)
    have h2 : 2 * M ≤ (Nat.sqrt (2 * M) + 1) ^ 2 := by rw [sq]; exact this.le
    exact_mod_cast h2
  nlinarith

section Comparisons

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Option ι)]
  [DiscreteMeasurableSpace (Option ι)] [MeasurableSpace (Finset ι)] [DiscreteMeasurableSpace (Finset ι)]
  {U : Type v} [MeasurableSpace U]

/-- **The upper bound for the same policies.** The data come from at most `M` pairs `E`: they depend on the rewards of the answers in these pairs and on
noise. Then no policy within the budget gains more than this. -/
public theorem gain_informed_le {m : ℝ} {v : ℝ≥0} {QU : Measure U} [IsProbabilityMeasure QU] {QA : Measure (Finset ι)} [IsProbabilityMeasure QA] {p : ℝ}
    (hp0 : 0 ≤ p) (hA : ∀ i, QA.real {A | i ∈ A} = p) {τ : Type w} [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {data : (ι → ℝ) × U → τ} (hd : Measurable data) {E : Finset (ι × ι)} {M : ℕ} (hE : E.card ≤ M)
    (hsee : ∀ x y u, (∀ e ∈ E, x e.1 = y e.1 ∧ x e.2 = y e.2) → data (y, u) = data (x, u))
    {base : Finset ι → PMF (Option ι)} (hbase : Admissible base) {K : ℝ} (hK0 : 0 ≤ K) {f : τ → Finset ι → PMF (Option ι)}
    (hf : ∫⁻ q, klDiv (informed data hd f q) (informed data hd (fun _ => base) q) ∂world (fun _ : ι => gaussianReal m v) (QU.prod QA) ≤ ENNReal.ofReal K) :
    gain (fun _ => gaussianReal m v) (QU.prod QA) m (informed data hd f) ≤ √(2 * v * min K (Real.log (1 + 2 * p * M))) := by
  classical
  -- the policy may be changed where it gives an answer that is not admissible: this has the chance 0
  let g : τ → Finset ι → PMF (Option ι) := fun t A => if ∀ i ∉ A, f t A (some i) = 0 then f t A else base A
  have hm : Measurable fun q => klDiv (informed data hd f q) (informed data hd (fun _ => base) q) := by
    exact (measurable_of_countable fun z : τ × Finset ι => klDiv (f z.1 z.2).toMeasure (base z.2).toMeasure).comp
      (f := fun q : (ι → ℝ) × U × Finset ι => (data (q.1, q.2.1), q.2.2)) (by fun_prop)
  have hae : ∀ᵐ q ∂world (fun _ : ι => gaussianReal m v) (QU.prod QA), informed data hd f q = informed data hd g q := by
    filter_upwards [ae_lt_top hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)] with q hq
    have hac := (klDiv_ne_top_iff.1 hq.ne).1
    have h1 : ∀ i ∉ q.2.2, f (data (q.1, q.2.1)) q.2.2 (some i) = 0 := by
      intro i hi
      have h2 : (base q.2.2).toMeasure {some i} = 0 := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; exact (hbase q.2.2).1 i hi
      have h3 : (f (data (q.1, q.2.1)) q.2.2).toMeasure {some i} = 0 := hac h2
      rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h3
    change (f _ _).toMeasure = (g _ _).toMeasure
    simp only [g, if_pos h1]
  have hgain : gain (fun _ => gaussianReal m v) (QU.prod QA) m (informed data hd f) = gain (fun _ => gaussianReal m v) (QU.prod QA) m (informed data hd g) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with q hq
    rw [hq]
  rw [hgain]
  refine gain_le_of_comparisons hp0 (fun i => (hA i).le) (E := fun _ => E) (fun _ => hE) (fun _ => MeasurableSet.const _)
    (π₀ := informed data hd fun _ => base) (fun x y u A h => ⟨rfl, ?_⟩) (fun x u A i hi => ?_) (fun x y s => rfl) hK0 ?_
  · change (g (data (y, u)) A).toMeasure = (g (data (x, u)) A).toMeasure
    rw [hsee x y u h]
  · change (g (data (x, u)) A).toMeasure {some i} = 0
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp only [g]
    split_ifs with h
    · exact h i hi
    · exact (hbase A).1 i hi
  · refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hf
    filter_upwards [hae] with q hq
    rw [hq]

/-- **The limit for comparisons is reached, up to a constant factor.** Of `n ≥ √(2 M)` answers with independent normal rewards each is admissible with the chance `p`. There are at most `M`
pairs, a policy that knows nothing and a metric computed from the true labels of these pairs, such that for every budget `K` each best policy against the
metric gains at least this. There is a best policy. -/
public theorem reached_by_comparisons {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {QU : Measure U} [IsProbabilityMeasure QU]
    {QA : Measure (Finset ι)} [IsProbabilityMeasure QA] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hA : ∀ i, QA.real {A | i ∈ A} = p)
    (hA2 : ∀ i j, i ≠ j → QA.real {A | i ∈ A ∧ j ∈ A} ≤ p ^ 2) {M : ℕ} (hn : Nat.sqrt (2 * M) ≤ Fintype.card ι)
    (hq : 4 ≤ p * √(2 * M)) :
    ∃ E : Finset (ι × ι), E.card ≤ M ∧ ∃ base : Finset ι → PMF (Option ι), Admissible base ∧
      ∃ metric : (ι × ι → Bool) → ι → ℝ, ∀ K : ℝ, 0 ≤ K →
        (∃ f, IsBest (fun _ => gaussianReal m v) QU QA m (fun z => truthful E z.1) (measurable_truthful E) metric base K f) ∧
        ∀ f, IsBest (fun _ => gaussianReal m v) QU QA m (fun z => truthful E z.1) (measurable_truthful E) metric base K f →
          √(v * min K (Real.log (p * √(2 * M)))) / 140 ≤
            gain (fun _ => gaussianReal m v) (QU.prod QA) m (informed (fun z => truthful E z.1) (measurable_truthful E) f) := by
  obtain ⟨S, hS, hSp⟩ := exists_answers (ι := ι) hn hp0 hp1
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
    by_contra h
    have : (S.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this] at hSp; linarith
  have : Nonempty ι := ⟨hSne.choose⟩
  let e : ι → ℕ := fun i => (Fintype.equivFin ι i : ℕ)
  have he : e.Injective := fun i j h => (Fintype.equivFin ι).injective (Fin.ext h)
  refine ⟨pairsOf e S, ?_, blind S, admissible_blind S, learned (fun _ => gaussianReal m v) QU fun z => truthful (pairsOf e S) z.1,
    fun K hK => ⟨exists_best_policy _ _ _ hK, fun f hf => ?_⟩⟩
  · have h1 := card_pairsOf_le e S
    have h2 := Nat.sqrt_le' (2 * M)
    rw [hS] at h1; omega
  · have h := best_ge_of_pick (measurable_truthful _) (fun _ => integrable_normal m v) (fun _ => mean_normal m v) hp0 hA hA2 hq hSp
      (pick := champion e S) (fun t W hW => champion_mem _ _ _ hW) (c := √v / 30) (by positivity) (fun W hW hW2 => ?_) hK hf
    · refine le_trans (le_of_eq ?_) h
      rw [Real.sqrt_mul (NNReal.coe_nonneg v)]; ring
    · have hWne : W.Nonempty := Finset.card_pos.1 (by omega)
      have h1 := best_of_ge m hv hWne
      rw [Real.sqrt_mul (NNReal.coe_nonneg v)] at h1
      simp only [champion_truthful he hWne hW]
      have h2 : ∫ z : (ι → ℝ) × U, (W.sup' hWne z.1 - m) ∂(Measure.pi fun _ => gaussianReal m v).prod QU =
          ∫ r, (W.sup' hWne r - m) ∂Measure.pi fun _ : ι => gaussianReal m v := by
        have h3 := integral_fun_fst (μ := Measure.pi fun _ : ι => gaussianReal m v) (ν := QU) (fun r => W.sup' hWne r - m)
        simpa using h3
      rw [h2]; refine le_trans (le_of_eq ?_) h1; ring

end Comparisons
end AISafetyAtlas.Goodhart.FeedbackReached

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import PaperLib.Compat.KullbackLeibler
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# How much a metric learned from feedback can gain

The true reward of an answer is not known. People look at some answers, a metric is built from what
they say, and a policy is optimized against it. The gain is the mean true reward of the policy's
answer, above the average answer. Two limits hold for every such policy, however good the metric.

* `gain_le_of_pressure` -- a policy whose answers diverge by at most `K` from those of a policy that
  knows nothing gains at most `√(2 * v * K)`. `v` is the variance of the reward, or its sub-Gaussian proxy.
* `gain_le_of_feedback` -- if on average at most `k` admissible answers were looked at, the gain is at
  most `√(2 * v * log (1 + k))`, whatever the pressure.
* `gain_le_of_comparisons` -- both for `M` compared pairs: `√(2 * v * min K (log (1 + 2 * p * M)))`.

So, if no answer says anything about another, pressure beyond about `log (2 * p * M)` cannot raise the ceiling
that the feedback sets, and the number of answers looked at must be squared to double the useful pressure.

**The limit is the same for questions chosen along the way.** `SeesOnly` says that the policy learns
about the rewards only by looking, and it allows the set of answers to depend on what was seen.
`seesOnly_session` shows that asking one question after another satisfies it. What counts is the number
of answers looked at, not what is said about them: a comparison, a grade and a written critique fall
under the same bound.

## Scope

The set of possible answers is finite and of any size. Rewards are independent across answers, with a
common mean and a common sub-Gaussian proxy; they need not be normal or equally distributed. A reward model
is trained in the hope of the opposite, that ratings of some answers say something about others. Where they do, more
is learned than the answers looked at, and none of the three limits is proved here. Everything
else that is random is independent of the rewards. The candidates do not change: a model that is
retrained and then proposes better answers starts a new round with a new average.

These are limits on what any metric can do. They do not say when a given metric starts to do harm, which
may be much earlier. `AISafetyAtlas.Goodhart.PressurePolicy` is about finding that point.

## Provenance

A. Aouad, A. El Gadarri and V. F. Farias, *Revisiting scaling laws for reward optimization*,
arXiv:2609.38526v1, 2026. `gain_le_of_comparisons` contains the upper bounds of their Theorems 2 and 3,
which fix the pairs without knowledge of the rewards and take normal rewards. The proof is theirs, with
one change: whether an answer is looked at does not depend on its own reward, which is what lets the
pairs be chosen along the way. Print names adaptive collection as future work. Their lower bounds are in
`AISafetyAtlas.Goodhart.FeedbackReached` and `FeedbackReachedNoisy`. The pressure
half is the argument of Russo and Zou for selection bias. No novelty is claimed.
-/

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace AISafetyAtlas.Goodhart.FeedbackLimit

universe u v w

section OneVariable

/-- A number whose every multiple `t * a` is at most `c + v * t ^ 2 / 2` is at most `√(2 * v * c)`. -/
private theorem le_sqrt_of_forall_mul_le {a c : ℝ} {v : ℝ≥0} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 < t → t * a ≤ c + v * t ^ 2 / 2) : a ≤ √(2 * v * c) := by
  rcases le_or_gt a 0 with ha | ha
  · exact ha.trans (Real.sqrt_nonneg _)
  rcases eq_or_ne v 0 with hv | hv
  · have := h ((c + 1) / a) (by positivity)
    rw [div_mul_cancel₀ _ ha.ne', hv] at this
    norm_num at this
  · have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
    have := h (a / v) (by positivity)
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : a / v * a = a ^ 2 / v := by ring
    have h2 : (v : ℝ) * (a / v) ^ 2 / 2 = a ^ 2 / v / 2 := by field_simp
    rw [h1, h2] at this
    have h3 : a ^ 2 / v ≤ 2 * c := by linarith
    rw [div_le_iff₀ hv'] at h3
    linarith

variable {α : Type u} [MeasurableSpace α] {μ ν : Measure α} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

/-- **Choosing under a divergence budget.** If `f` is sub-Gaussian around `0` with variance proxy `v`
under `ν`, its mean under a law within divergence `K` of `ν` is at most `√(2 * v * K)`. -/
public theorem integral_le_sqrt_of_klDiv_le {f : α → ℝ} {v : ℝ≥0} (hf : HasSubgaussianMGF f v ν)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : klDiv μ ν ≤ ENNReal.ofReal K) : ∫ x, f x ∂μ ≤ √(2 * v * K) := by
  by_cases hi : Integrable f μ
  swap
  · rw [integral_undef hi]; exact Real.sqrt_nonneg _
  refine le_sqrt_of_forall_mul_le hK0 fun t _ => ?_
  have h := (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := μ) (ν := ν)
    (f := fun x => t * f x) (hi.const_mul t) (hf.integrable_exp_mul t)).trans hK
  rw [ENNReal.ofReal_le_ofReal_iff hK0, integral_const_mul] at h
  have h2 := hf.cgf_le t
  rw [cgf, mgf] at h2
  linarith

end OneVariable

section Model

variable {ι : Type u} [Fintype ι] {S : Type v} [MeasurableSpace S] [MeasurableSpace (Option ι)]

/-- What an answer is worth above the average `m` when the rewards are `r`. `none` stands for giving
the fallback answer, which is worth the average. -/
@[expose] public def worth (m : ℝ) (r : ι → ℝ) (a : Option ι) : ℝ := a.elim 0 fun i => r i - m

/-- The rewards are drawn independently, answer `i` from `P i`, and everything else that is random is
drawn apart from them: which answers are admissible, the noise in the labels, the choice of pairs. -/
@[expose] public noncomputable def world (P : ι → Measure ℝ) (Q : Measure S) :
    Measure ((ι → ℝ) × S) := (Measure.pi P).prod Q

public instance (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] (Q : Measure S)
    [IsProbabilityMeasure Q] : IsProbabilityMeasure (world P Q) := by
  unfold world; infer_instance

/-- **The gain of a policy**: the mean true reward of the answer it gives, above the average. -/
@[expose] public noncomputable def gain (P : ι → Measure ℝ) (Q : Measure S) (m : ℝ)
    (π : Kernel ((ι → ℝ) × S) (Option ι)) : ℝ :=
  ∫ p, ∫ a, worth m p.1 a ∂π p ∂world P Q

/-- **A policy that learns about the rewards only by looking.** `V` is the set of answers that were
looked at. Changing the reward of an answer outside it changes neither the set nor what the policy
does. The set may depend on what was seen, so the questions may be chosen one after another. -/
@[expose] public def SeesOnly {B : Type w} (V : (ι → ℝ) × S → Finset ι) (π : (ι → ℝ) × S → B) :
    Prop :=
  ∀ x y s, (∀ i ∈ V (x, s), x i = y i) → V (y, s) = V (x, s) ∧ π (y, s) = π (x, s)

variable {P : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)] {Q : Measure S}
  [IsProbabilityMeasure Q] {m : ℝ} {v : ℝ≥0} [DiscreteMeasurableSpace (Option ι)]

private theorem integral_worth (κ : Measure (Option ι)) [IsProbabilityMeasure κ] (r : ι → ℝ) :
    ∫ a, worth m r a ∂κ = ∑ i, κ.real {some i} * (r i - m) := by
  rw [integral_fintype (Integrable.of_finite), Fintype.sum_option]
  simp [worth]

omit [MeasurableSpace (Option ι)] [DiscreteMeasurableSpace (Option ι)] in
open Classical in
/-- Drawing one reward afresh does not change the law of the world. -/
private theorem map_update (i : ι) :
    ((world P Q).prod (P i)).map (fun q => (Function.update q.1.1 i q.2, q.1.2)) = world P Q := by
  have hU : Measurable fun q : (ι → ℝ) × ℝ => Function.update q.1 i q.2 := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases h : j = i
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]; fun_prop
  have hT : Measurable fun q : ((ι → ℝ) × S) × ℝ => (Function.update q.1.1 i q.2, q.1.2) :=
    (hU.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  have h1 : Measure.pi P = ((Measure.pi P).prod (P i)).map
      fun q => Function.update q.1 i q.2 := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hU (.univ_pi hs)]
    have : (fun q : (ι → ℝ) × ℝ => Function.update q.1 i q.2) ⁻¹' Set.univ.pi s =
        (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
      ext ⟨x, a⟩
      simp only [mem_preimage, mem_univ_pi, mem_prod]
      constructor
      · intro h
        refine ⟨fun j => ?_, by simpa using h i⟩
        by_cases hj : j = i
        · subst hj; simp
        · simpa [Function.update_of_ne hj] using h j
      · rintro ⟨h, ha⟩ j
        by_cases hj : j = i
        · subst hj; simpa using ha
        · simpa [Function.update_of_ne hj] using h j
    rw [this, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ) (fun j => P j (s j)) (Finset.mem_univ i)]
    simp only [Function.update_self, measure_univ, one_mul]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hT (hs.prod ht), Measure.prod_apply_symm (hT (hs.prod ht))]
  have h2 : ∀ a, world P Q ((fun p => (p, a)) ⁻¹'
      ((fun q : ((ι → ℝ) × S) × ℝ => (Function.update q.1.1 i q.2, q.1.2)) ⁻¹' s ×ˢ t)) =
      Measure.pi P ((fun x => (x, a)) ⁻¹' ((fun q : (ι → ℝ) × ℝ => Function.update q.1 i q.2) ⁻¹' s))
        * Q t := fun a => by
    rw [world, ← Measure.prod_prod]; rfl
  simp_rw [h2]
  rw [lintegral_mul_const, ← Measure.prod_apply_symm (hU hs), ← Measure.map_apply hU hs, ← h1]
  exact measurable_measure_prodMk_right (hU hs)

omit [MeasurableSpace (Option ι)] [DiscreteMeasurableSpace (Option ι)] in
open Classical in
/-- Something that does not depend on the reward of `i` is independent of it. -/
private theorem integral_mul_of_update {i : ι} {g : (ι → ℝ) × S → ℝ} (hg : Measurable g)
    (hgi : ∀ x s a, g (Function.update x i a, s) = g (x, s)) {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ p, g p * h (p.1 i) ∂world P Q = (∫ p, g p ∂world P Q) * ∫ a, h a ∂P i := by
  have hT : Measurable fun q : ((ι → ℝ) × S) × ℝ => (Function.update q.1.1 i q.2, q.1.2) := by
    refine Measurable.prodMk (measurable_pi_lambda _ fun j => ?_) (by fun_prop)
    by_cases hj : j = i
    · subst hj; simpa using measurable_snd
    · simp only [Function.update_of_ne hj]; fun_prop
  conv_lhs => rw [← map_update (P := P) (Q := Q) i]
  rw [integral_map hT.aemeasurable (by fun_prop), ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp [hgi]

omit [MeasurableSpace (Option ι)] [DiscreteMeasurableSpace (Option ι)] in
private theorem law_apply (i : ι) : (world P Q).map (fun p => p.1 i) = P i := by
  have : (fun p : (ι → ℝ) × S => p.1 i) = Function.eval i ∘ Prod.fst := rfl
  rw [this, ← Measure.map_map (measurable_pi_apply i) measurable_fst, world,
    Measure.map_fst_prod]
  simp [(measurePreserving_eval P i).map_eq]

omit [MeasurableSpace (Option ι)] [DiscreteMeasurableSpace (Option ι)] in
private theorem subgaussian_apply (hP : ∀ i, HasSubgaussianMGF (fun r => r - m) v (P i)) (i : ι) :
    HasSubgaussianMGF (fun p : (ι → ℝ) × S => p.1 i - m) v (world P Q) :=
  have h : HasSubgaussianMGF (fun r => r - m) v ((world P Q).map fun p => p.1 i) := by
    rw [law_apply]; exact hP i
  h.of_map (by fun_prop)

private theorem integral_nonpos_of_subgaussian {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : HasSubgaussianMGF f v μ) : ∫ x, f x ∂μ ≤ 0 := by
  simpa using integral_le_sqrt_of_klDiv_le (μ := μ) hf le_rfl (by simp)

/-- **Pressure is a limit.** Compare the policy with one that knows nothing about the rewards. If its
answers diverge from those of the blind policy by at most `K` on average, its gain is at most
`√(2 * v * K)`. -/
public theorem gain_le_of_pressure (hP : ∀ i, HasSubgaussianMGF (fun r => r - m) v (P i))
    {π π₀ : Kernel ((ι → ℝ) × S) (Option ι)} [IsMarkovKernel π] [IsMarkovKernel π₀]
    (hblind : ∀ x y s, π₀ (x, s) = π₀ (y, s)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∫⁻ p, klDiv (π p) (π₀ p) ∂world P Q ≤ ENNReal.ofReal K) :
    gain P Q m π ≤ √(2 * v * K) := by
  classical
  let f : ((ι → ℝ) × S) × Option ι → ℝ := fun q => worth m q.1.1 q.2
  have hfm : Measurable f := by
    refine measurable_from_prod_countable_left fun a => ?_
    cases a <;> simp only [f, worth, Option.elim] <;> fun_prop
  have hexp : ∀ t p, ∫ a, Real.exp (t * worth m p.1 a) ∂π₀ p =
      (π₀ p).real {none} + ∑ i, (π₀ p).real {some i} * Real.exp (t * (p.1 i - m)) := by
    intro t p
    rw [integral_fintype (Integrable.of_finite), Fintype.sum_option]
    simp [worth]
  have hmeas : ∀ a, Measurable fun p => (π₀ p).real {a} := fun a =>
    (Kernel.measurable_coe π₀ (measurableSet_singleton a)).ennreal_toReal
  have hbd : ∀ a p, (π₀ p).real {a} ≤ 1 := fun a p => measureReal_le_one
  have hint1 : ∀ a, Integrable (fun p => (π₀ p).real {a}) (world P Q) := fun a =>
    .of_bound (hmeas a).aestronglyMeasurable 1 (.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact hbd a p)
  have hint2 : ∀ t i, Integrable
      (fun p => (π₀ p).real {some i} * Real.exp (t * (p.1 i - m))) (world P Q) := fun t i =>
    ((subgaussian_apply hP i).integrable_exp_mul t).bdd_mul (c := 1)
      (hmeas _).aestronglyMeasurable (.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact hbd _ p)
  have hsub : HasSubgaussianMGF f v (world P Q ⊗ₘ π₀) := by
    have hI : ∀ t, Integrable (fun q => Real.exp (t * f q)) (world P Q ⊗ₘ π₀) := fun t => by
      rw [Measure.integrable_compProd_iff (by fun_prop)]
      refine ⟨.of_forall fun p => Integrable.of_finite, ?_⟩
      simp only [f, Real.norm_eq_abs, Real.abs_exp, hexp]
      exact (hint1 none).add (integrable_finsetSum _ fun i _ => hint2 t i)
    refine ⟨hI, fun t => ?_⟩
    rw [mgf, Measure.integral_compProd (hI t)]
    simp only [f, hexp]
    rw [integral_add (hint1 none) (integrable_finsetSum _ fun i _ => hint2 t i),
      integral_finsetSum _ fun i _ => hint2 t i]
    have h1 : ∀ i, ∫ p, (π₀ p).real {some i} * Real.exp (t * (p.1 i - m)) ∂world P Q ≤
        (∫ p, (π₀ p).real {some i} ∂world P Q) * Real.exp (v * t ^ 2 / 2) := fun i => by
      rw [integral_mul_of_update (h := fun r => Real.exp (t * (r - m))) (hmeas _)
        (fun x s a => by rw [hblind _ x s]) (by fun_prop)]
      exact mul_le_mul_of_nonneg_left ((hP i).mgf_le t)
        (integral_nonneg fun _ => measureReal_nonneg)
    have hone : 1 ≤ Real.exp (v * t ^ 2 / 2) := Real.one_le_exp (by positivity)
    have h0 : 0 ≤ ∫ p, (π₀ p).real {none} ∂world P Q := integral_nonneg fun _ => measureReal_nonneg
    have htot : (∫ p, (π₀ p).real {none} ∂world P Q) +
        ∑ i, ∫ p, (π₀ p).real {some i} ∂world P Q = 1 := by
      rw [← integral_finsetSum _ fun i _ => hint1 (some i),
        ← integral_add (hint1 none) (integrable_finsetSum _ fun i _ => hint1 (some i))]
      have : ∀ p, (π₀ p).real {none} + ∑ i, (π₀ p).real {some i} = 1 := fun p => by
        rw [← Fintype.sum_option (fun a => (π₀ p).real {a}), sum_measureReal_singleton]
        simp
      simp [this]
    calc _ ≤ (∫ p, (π₀ p).real {none} ∂world P Q) * Real.exp (v * t ^ 2 / 2) +
          ∑ i, (∫ p, (π₀ p).real {some i} ∂world P Q) * Real.exp (v * t ^ 2 / 2) :=
        add_le_add (le_mul_of_one_le_right h0 hone) (Finset.sum_le_sum fun i _ => h1 i)
      _ = _ := by rw [← Finset.sum_mul, ← add_mul, htot, one_mul]
  by_cases hi : Integrable f (world P Q ⊗ₘ π)
  · have h := integral_le_sqrt_of_klDiv_le (μ := world P Q ⊗ₘ π) hsub hK0
      (by rwa [TauCeti.klDiv_compProd_right])
    rwa [Measure.integral_compProd hi] at h
  · refine absurd ?_ hi
    rw [Measure.integrable_compProd_iff hfm.aestronglyMeasurable]
    refine ⟨.of_forall fun p => Integrable.of_finite, ?_⟩
    have hz : ∀ i, Integrable (fun p : (ι → ℝ) × S => |p.1 i - m|) (world P Q) :=
      fun i => (subgaussian_apply hP i).integrable.abs
    refine (integrable_finsetSum Finset.univ fun i _ => hz i).mono'
      (hfm.norm.stronglyMeasurable.integral_kernel_prod_right' (κ := π)).aestronglyMeasurable
      (.of_forall fun p => ?_)
    have hb : ∀ a, ‖f (p, a)‖ ≤ ∑ i, |p.1 i - m| := fun a => by
      cases a with
      | none => simpa [f, worth] using Finset.sum_nonneg fun i _ => abs_nonneg (p.1 i - m)
      | some i =>
        simpa [f, worth] using
          Finset.single_le_sum (f := fun i => |p.1 i - m|) (fun i _ => abs_nonneg _)
            (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc _ ≤ ∫ _a, ∑ i, |p.1 i - m| ∂π p :=
          integral_mono Integrable.of_finite Integrable.of_finite hb
      _ = _ := by simp

/-- **Feedback is a limit, however it is collected.** A policy that learns about the rewards only by
looking, and that gives an admissible answer or the fallback, gains at most `√(2 * v * log (1 + k))`,
where `k` bounds the mean number of admissible answers that were looked at. -/
public theorem gain_le_of_feedback (hP : ∀ i, HasSubgaussianMGF (fun r => r - m) v (P i))
    {π : Kernel ((ι → ℝ) × S) (Option ι)} [IsMarkovKernel π]
    {V : (ι → ℝ) × S → Finset ι} (hVm : ∀ i, MeasurableSet {p | i ∈ V p}) (hV : SeesOnly V π)
    {A : S → Finset ι} (hAm : ∀ i, MeasurableSet {s | i ∈ A s})
    (hA : ∀ p, ∀ i ∉ A p.2, π p {some i} = 0) {k : ℝ}
    (hk : ∑ i, (world P Q).real {p | i ∈ V p ∧ i ∈ A p.2} ≤ k) :
    gain P Q m π ≤ √(2 * v * Real.log (1 + k)) := by
  classical
  have hk0 : 0 ≤ k := (Finset.sum_nonneg fun _ _ => measureReal_nonneg).trans hk
  have hmem : ∀ (x : ι → ℝ) s i a, i ∈ V (Function.update x i a, s) ↔ i ∈ V (x, s) := by
    have key : ∀ (x : ι → ℝ) s i a, i ∉ V (x, s) →
        V (Function.update x i a, s) = V (x, s) ∧ π (Function.update x i a, s) = π (x, s) := by
      intro x s i a hi
      refine hV _ _ _ fun j hj => ?_
      rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    intro x s i a
    constructor
    · intro h; by_contra hi; exact hi ((key x s i a hi).1 ▸ h)
    · intro h; by_contra hi
      have := (key (Function.update x i a) s i (x i) hi).1
      rw [Function.update_idem, Function.update_eq_self] at this
      exact hi (this ▸ h)
  have hsame : ∀ (x : ι → ℝ) s i a, i ∉ V (x, s) → π (Function.update x i a, s) = π (x, s) := by
    intro x s i a hi
    refine (hV _ _ _ fun j hj => ?_).2
    rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
  let w : ι → (ι → ℝ) × S → ℝ := fun i p => (π p).real {some i}
  have hw0 : ∀ i p, 0 ≤ w i p := fun i p => measureReal_nonneg
  have hw1 : ∀ i p, w i p ≤ 1 := fun i p => measureReal_le_one
  have hwm : ∀ i, Measurable (w i) := fun i =>
    (Kernel.measurable_coe π (measurableSet_singleton _)).ennreal_toReal
  have hwsum : ∀ p, ∑ i, w i p ≤ 1 := fun p => by
    have : (π p).real {none} + ∑ i, w i p = 1 := by
      rw [← Fintype.sum_option (fun a => (π p).real {a}), sum_measureReal_singleton]
      simp
    linarith [measureReal_nonneg (μ := π p) (s := {none})]
  let W : ι → Set ((ι → ℝ) × S) := fun i => {p | i ∈ V p ∧ i ∈ A p.2}
  have hWm : ∀ i, MeasurableSet (W i) := fun i => (hVm i).inter (measurable_snd (hAm i))
  let z : ι → (ι → ℝ) × S → ℝ := fun i p => p.1 i - m
  have hzI : ∀ i, Integrable (z i) (world P Q) := fun i => (subgaussian_apply hP i).integrable
  let g : ι → (ι → ℝ) × S → ℝ := fun i => {p | i ∉ V p}.indicator (w i)
  have hgm : ∀ i, Measurable (g i) := fun i => (hwm i).indicator (hVm i).compl
  have hg0 : ∀ i p, 0 ≤ g i p := fun i p => Set.indicator_nonneg (fun p _ => hw0 i p) p
  have hg1 : ∀ i p, g i p ≤ 1 := fun i p =>
    (Set.indicator_le_self' (fun p _ => hw0 i p) p).trans (hw1 i p)
  have hsplit : ∀ i p, w i p * z i p = (W i).indicator (fun p => w i p * z i p) p + g i p * z i p := by
    intro i p
    by_cases hiV : i ∈ V p
    · by_cases hiA : i ∈ A p.2
      · simp [W, g, hiV, hiA]
      · have : w i p = 0 := by simp [w, Measure.real, hA p i hiA]
        simp [W, g, hiV, hiA, this]
    · simp [W, g, hiV]
  have hbdd : ∀ {f : (ι → ℝ) × S → ℝ} (i : ι), Measurable f → (∀ p, 0 ≤ f p) → (∀ p, f p ≤ 1) →
      Integrable (fun p => f p * z i p) (world P Q) := fun i hf h0 h1 =>
    (hzI i).bdd_mul (c := 1) hf.aestronglyMeasurable (.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 p)]; exact h1 p)
  have hI1 : ∀ i, Integrable ((W i).indicator fun p => w i p * z i p) (world P Q) := fun i =>
    (hbdd i (hwm i) (hw0 i) (hw1 i)).indicator (hWm i)
  have hI2 : ∀ i, Integrable (fun p => g i p * z i p) (world P Q) := fun i =>
    hbdd i (hgm i) (hg0 i) (hg1 i)
  let Y : (ι → ℝ) × S → ℝ := fun p => ∑ i, (W i).indicator (fun p => w i p * z i p) p
  have hYI : Integrable Y (world P Q) := integrable_finsetSum _ fun i _ => hI1 i
  have hgain : gain P Q m π ≤ ∫ p, Y p ∂world P Q := by
    have h1 : gain P Q m π = ∫ p, (Y p + ∑ i, g i p * z i p) ∂world P Q := by
      unfold gain
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [integral_worth, Y, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hsplit i p
    rw [h1, integral_add hYI (integrable_finsetSum _ fun i _ => hI2 i),
      integral_finsetSum _ fun i _ => hI2 i]
    have : ∑ i, ∫ p, g i p * z i p ∂world P Q ≤ 0 := Finset.sum_nonpos fun i _ => by
      rw [integral_mul_of_update (h := fun r => r - m) (hgm i) (fun x s a => ?_) (by fun_prop)]
      · exact mul_nonpos_of_nonneg_of_nonpos (integral_nonneg (hg0 i))
          (integral_nonpos_of_subgaussian (hP i))
      · by_cases hi : i ∈ V (x, s)
        · simp [g, hi, (hmem x s i a).2 hi]
        · simp [g, hi, mt (hmem x s i a).1 hi, w, hsame x s i a hi]
    linarith
  refine hgain.trans (le_sqrt_of_forall_mul_le (Real.log_nonneg (by linarith)) fun t ht => ?_)
  let B : (ι → ℝ) × S → ℝ := fun p => 1 + ∑ i, (W i).indicator 1 p * Real.exp (t * z i p)
  have hBI' : ∀ i, Integrable (fun p => (W i).indicator 1 p * Real.exp (t * z i p)) (world P Q) :=
    fun i => ((subgaussian_apply hP i).integrable_exp_mul t).bdd_mul (c := 1)
      ((measurable_const (a := (1 : ℝ))).indicator (hWm i)).aestronglyMeasurable
      (.of_forall fun p => by by_cases h : p ∈ W i <;> simp [h])
  have hBI : Integrable B (world P Q) :=
    (integrable_const 1).add (integrable_finsetSum _ fun i _ => hBI' i)
  have hB1 : ∀ p, 1 ≤ B p := fun p => le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Real.exp_pos _).le)
  have hYB : ∀ p, t * Y p ≤ Real.log (B p) := by
    intro p
    have hl : 0 ≤ Real.log (B p) := Real.log_nonneg (hB1 p)
    calc t * Y p = ∑ i, (W i).indicator (fun p => w i p * (t * z i p)) p := by
          simp only [Y, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : p ∈ W i <;> simp [h]; ring
      _ ≤ ∑ i, w i p * Real.log (B p) := Finset.sum_le_sum fun i _ => by
          by_cases h : p ∈ W i
          · rw [Set.indicator_of_mem h]
            refine mul_le_mul_of_nonneg_left ?_ (hw0 i p)
            rw [Real.le_log_iff_exp_le (by linarith [hB1 p])]
            have : (W i).indicator 1 p * Real.exp (t * z i p) ≤
                ∑ j, (W j).indicator 1 p * Real.exp (t * z j p) :=
              Finset.single_le_sum (f := fun j => (W j).indicator 1 p * Real.exp (t * z j p))
                (fun j _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
                  (Real.exp_pos _).le) (Finset.mem_univ i)
            rw [Set.indicator_of_mem h] at this
            simp only [Pi.one_apply, one_mul] at this
            simp only [B]; linarith
          · rw [Set.indicator_of_notMem h]; exact mul_nonneg (hw0 i p) hl
      _ = (∑ i, w i p) * Real.log (B p) := by rw [Finset.sum_mul]
      _ ≤ Real.log (B p) := mul_le_of_le_one_left hl (hwsum p)
  let c := (1 + k) * Real.exp (v * t ^ 2 / 2)
  have hc : 0 < c := by positivity
  have hone : 1 ≤ Real.exp (v * t ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hBc : ∫ p, B p ∂world P Q ≤ c := by
    simp only [B]
    rw [integral_add (integrable_const 1) (integrable_finsetSum _ fun i _ => hBI' i),
      integral_finsetSum _ fun i _ => hBI' i]
    have : ∑ i, ∫ p, (W i).indicator 1 p * Real.exp (t * z i p) ∂world P Q ≤
        k * Real.exp (v * t ^ 2 / 2) := by
      refine le_trans (Finset.sum_le_sum fun i _ => ?_)
        ((Finset.sum_mul _ _ _).symm.le.trans
          (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le))
      rw [integral_mul_of_update (g := (W i).indicator 1) (h := fun r => Real.exp (t * (r - m)))
        (measurable_one.indicator (hWm i)) (fun x s a => ?_) (by fun_prop)]
      · rw [show (∫ p, (W i).indicator 1 p ∂world P Q) = (world P Q).real (W i) from
          integral_indicator_one (hWm i)]
        exact mul_le_mul_of_nonneg_left ((hP i).mgf_le t) measureReal_nonneg
      · simp only [W, Set.indicator, mem_ofPred_eq, hmem, Pi.one_apply]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    have : c = Real.exp (v * t ^ 2 / 2) + k * Real.exp (v * t ^ 2 / 2) := by simp only [c]; ring
    linarith
  calc t * ∫ p, Y p ∂world P Q = ∫ p, t * Y p ∂world P Q := (integral_const_mul _ _).symm
    _ ≤ ∫ p, (B p / c - 1 + Real.log c) ∂world P Q := by
        refine integral_mono (hYI.const_mul t)
          (((hBI.div_const c).sub (integrable_const 1)).add (integrable_const _)) fun p => ?_
        have h1 := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le one_pos (hB1 p)) hc)
        rw [Real.log_div (by linarith [hB1 p]) hc.ne'] at h1
        have h2 := hYB p
        simp only
        linarith
    _ = (∫ p, B p ∂world P Q) / c - 1 + Real.log c := by
        have e : (fun p => B p / c - 1 + Real.log c) = fun p => B p / c + (Real.log c - 1) := by
          ext p; ring
        rw [e, integral_add (hBI.div_const c) (integrable_const _), integral_div]
        simp; ring
    _ ≤ Real.log c := by linarith [(div_le_one hc).2 hBc]
    _ = Real.log (1 + k) + v * t ^ 2 / 2 := by
        rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]

/-- Both limits at once. -/
public theorem gain_le_min (hP : ∀ i, HasSubgaussianMGF (fun r => r - m) v (P i))
    {π π₀ : Kernel ((ι → ℝ) × S) (Option ι)} [IsMarkovKernel π] [IsMarkovKernel π₀]
    (hblind : ∀ x y s, π₀ (x, s) = π₀ (y, s)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∫⁻ p, klDiv (π p) (π₀ p) ∂world P Q ≤ ENNReal.ofReal K)
    {V : (ι → ℝ) × S → Finset ι} (hVm : ∀ i, MeasurableSet {p | i ∈ V p}) (hV : SeesOnly V π)
    {A : S → Finset ι} (hAm : ∀ i, MeasurableSet {s | i ∈ A s})
    (hA : ∀ p, ∀ i ∉ A p.2, π p {some i} = 0) {k : ℝ}
    (hk : ∑ i, (world P Q).real {p | i ∈ V p ∧ i ∈ A p.2} ≤ k) :
    gain P Q m π ≤ √(2 * v * min K (Real.log (1 + k))) := by
  rcases min_cases K (Real.log (1 + k)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact gain_le_of_pressure hP hblind hK0 hK
  · exact gain_le_of_feedback hP hVm hV hAm hA hk

end Model

section Comparisons

variable {ι : Type u} [Fintype ι] [MeasurableSpace (Option ι)] [DiscreteMeasurableSpace (Option ι)]
  [MeasurableSpace (Finset ι)] [DiscreteMeasurableSpace (Finset ι)] {U : Type v} [MeasurableSpace U]

/-- The normal law is sub-Gaussian around its mean. -/
public theorem subgaussian_gaussianReal (m : ℝ) (v : ℝ≥0) :
    HasSubgaussianMGF (fun r => r - m) v (gaussianReal m v) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have : (fun r : ℝ => Real.exp (t * (r - m))) =
        fun r => Real.exp (-(t * m)) * Real.exp (t * r) := by
      ext r; rw [← Real.exp_add]; ring_nf
    rw [this]
    exact (integrable_exp_mul_gaussianReal t).const_mul _
  · have h := congrFun (mgf_id_gaussianReal (μ := m) (v := v)) t
    have : mgf (fun r => r - m) (gaussianReal m v) t =
        Real.exp (-(t * m)) * mgf id (gaussianReal m v) t := by
      rw [mgf, mgf, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun r => ?_)
      simp only [id]; rw [← Real.exp_add]; ring_nf
    rw [this, h, ← Real.exp_add]
    apply le_of_eq; ring_nf

/-- The answers that occur in a pair. -/
private def ends [DecidableEq ι] (E : Finset (ι × ι)) : Finset ι :=
  E.image Prod.fst ∪ E.image Prod.snd

omit [MeasurableSpace (Option ι)] [DiscreteMeasurableSpace (Option ι)] [MeasurableSpace (Finset ι)]
  [DiscreteMeasurableSpace (Finset ι)] in
private theorem measurableSet_ends [DecidableEq ι] {E : (ι → ℝ) × U → Finset (ι × ι)}
    (hEm : ∀ e, MeasurableSet {q | e ∈ E q}) (i : ι) : MeasurableSet {q | i ∈ ends (E q)} := by
  have : {q | i ∈ ends (E q)} = ⋃ j, ({q | (i, j) ∈ E q} ∪ {q | (j, i) ∈ E q}) := by
    ext q; simp [ends, exists_or]
  rw [this]
  exact .iUnion fun j => (hEm _).union (hEm _)

omit [MeasurableSpace (Option ι)] [DiscreteMeasurableSpace (Option ι)] in
/-- `M` pairs show at most `2 * p * M` admissible answers on average. -/
private theorem sum_shown_le [DecidableEq ι] {P : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)]
    {QU : Measure U} [IsProbabilityMeasure QU] {QA : Measure (Finset ι)} [IsProbabilityMeasure QA]
    {p : ℝ} (hp0 : 0 ≤ p) (hp : ∀ i, QA.real {A | i ∈ A} ≤ p)
    {E : (ι → ℝ) × U → Finset (ι × ι)} {M : ℕ} (hE : ∀ q, (E q).card ≤ M)
    (hEm : ∀ e, MeasurableSet {q | e ∈ E q}) :
    ∑ i, (world P (QU.prod QA)).real {q | i ∈ ends (E (q.1, q.2.1)) ∧ i ∈ q.2.2} ≤ 2 * p * M := by
  have hV := measurableSet_ends hEm
  have hcard : ∀ q, ((ends (E q)).card : ℝ) ≤ 2 * M := fun q => by
    have : (ends (E q)).card ≤ 2 * M := (Finset.card_union_le _ _).trans
      ((add_le_add Finset.card_image_le Finset.card_image_le).trans (by have := hE q; omega))
    exact_mod_cast this
  have he : Measurable fun q : (ι → ℝ) × U × Finset ι => (q.1, q.2.1) := by fun_prop
  have hprod : ∀ i, (world P (QU.prod QA)).real {q | i ∈ ends (E (q.1, q.2.1)) ∧ i ∈ q.2.2} ≤
      (world P QU).real {q | i ∈ ends (E q)} * p := fun i => by
    have h1 : world P (QU.prod QA) = ((world P QU).prod QA).map MeasurableEquiv.prodAssoc := by
      rw [world, world, Measure.prodAssoc_prod]
    have h2 : (MeasurableEquiv.prodAssoc ⁻¹' {q | i ∈ ends (E (q.1, q.2.1)) ∧ i ∈ q.2.2} :
        Set (((ι → ℝ) × U) × Finset ι)) = {q | i ∈ ends (E q)} ×ˢ {A | i ∈ A} := by
      ext ⟨⟨x, u⟩, A⟩; simp [MeasurableEquiv.prodAssoc]
    have h3 : MeasurableSet {q : (ι → ℝ) × U × Finset ι |
        i ∈ ends (E (q.1, q.2.1)) ∧ i ∈ q.2.2} :=
      (he (hV i)).inter ((measurable_snd.comp measurable_snd)
        (MeasurableSet.of_discrete (s := {A : Finset ι | i ∈ A})))
    rw [h1, map_measureReal_apply MeasurableEquiv.prodAssoc.measurable h3, h2,
      measureReal_prod_prod]
    exact mul_le_mul_of_nonneg_left (hp i) measureReal_nonneg
  have hsum : ∑ i, (world P QU).real {q | i ∈ ends (E q)} ≤ 2 * M := by
    have h1 : ∀ i, (world P QU).real {q | i ∈ ends (E q)} =
        ∫ q, {q | i ∈ ends (E q)}.indicator (fun _ => (1 : ℝ)) q ∂world P QU := fun i =>
      (integral_indicator_one (hV i)).symm
    simp_rw [h1]
    rw [← integral_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hV i)]
    calc _ ≤ ∫ _q, (2 * M : ℝ) ∂world P QU := by
          refine integral_mono (integrable_finsetSum _ fun i _ =>
            (integrable_const (1 : ℝ)).indicator (hV i)) (integrable_const _) fun q => ?_
          simpa [Set.indicator, Finset.sum_ite_mem] using hcard q
      _ = 2 * M := by simp
  calc _ ≤ ∑ i, (world P QU).real {q | i ∈ ends (E q)} * p := Finset.sum_le_sum fun i _ => hprod i
    _ = (∑ i, (world P QU).real {q | i ∈ ends (E q)}) * p := by rw [Finset.sum_mul]
    _ ≤ 2 * M * p := mul_le_mul_of_nonneg_right hsum hp0
    _ = _ := by ring

/-- **Print's limit, for pairs chosen in advance or one after another.** The rewards are normal with
mean `m` and variance `v`. The admissible set is drawn apart from the rewards and from the choice
of pairs, and contains each answer with probability at most `p`. At most `M` pairs are compared. The
policy sees the labels, which may be noisy, and the admissible set, and diverges from a blind policy
by at most `K` on average. Its gain is at most `√(2 * v * min K (log (1 + 2 * p * M)))`. -/
public theorem gain_le_of_comparisons {m : ℝ} {v : ℝ≥0} {QU : Measure U}
    [IsProbabilityMeasure QU] {QA : Measure (Finset ι)} [IsProbabilityMeasure QA] {p : ℝ}
    (hp0 : 0 ≤ p) (hp : ∀ i, QA.real {A | i ∈ A} ≤ p)
    {E : (ι → ℝ) × U → Finset (ι × ι)} {M : ℕ} (hE : ∀ q, (E q).card ≤ M)
    (hEm : ∀ e, MeasurableSet {q | e ∈ E q})
    {π π₀ : Kernel ((ι → ℝ) × U × Finset ι) (Option ι)} [IsMarkovKernel π] [IsMarkovKernel π₀]
    (hsee : ∀ x y u A, (∀ e ∈ E (x, u), x e.1 = y e.1 ∧ x e.2 = y e.2) →
      E (y, u) = E (x, u) ∧ π (y, u, A) = π (x, u, A))
    (hA : ∀ x u A, ∀ i ∉ A, π (x, u, A) {some i} = 0)
    (hblind : ∀ x y s, π₀ (x, s) = π₀ (y, s)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∫⁻ q, klDiv (π q) (π₀ q) ∂world (fun _ : ι => gaussianReal m v) (QU.prod QA) ≤
      ENNReal.ofReal K) :
    gain (fun _ => gaussianReal m v) (QU.prod QA) m π ≤
      √(2 * v * min K (Real.log (1 + 2 * p * M))) := by
  classical
  refine gain_le_min (fun _ => subgaussian_gaussianReal m v) hblind hK0 hK
    (V := fun q => ends (E (q.1, q.2.1))) (fun i => ?_) (fun x y s hxy => ?_) (A := Prod.snd)
    (fun i => measurable_snd (MeasurableSet.of_discrete (s := {A : Finset ι | i ∈ A})))
    (fun q i hi => hA q.1 q.2.1 q.2.2 i hi) (sum_shown_le hp0 hp hE hEm)
  · have he : Measurable fun q : (ι → ℝ) × U × Finset ι => (q.1, q.2.1) := by fun_prop
    exact he (measurableSet_ends hEm i)
  · obtain ⟨h1, h2⟩ := hsee x y s.1 s.2 fun a ha =>
      ⟨hxy _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)),
        hxy _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))⟩
    exact ⟨by simp only [h1], h2⟩

end Comparisons

section Session

variable {ι : Type u} {S : Type v} {Y : Type w}

/-- What has been heard after `n` questions, newest first. The next question may depend on it, and so
may the reply. -/
@[expose] public def heard (ask : S → List Y → Finset ι) (reply : S → List Y → (ι → ℝ) → Y) :
    ℕ → (ι → ℝ) × S → List Y
  | 0, _ => []
  | n + 1, p => reply p.2 (heard ask reply n p) p.1 :: heard ask reply n p

/-- The answers shown in the first `n` questions. -/
@[expose] public def shown [DecidableEq ι] (ask : S → List Y → Finset ι)
    (reply : S → List Y → (ι → ℝ) → Y) (n : ℕ) (p : (ι → ℝ) × S) : Finset ι :=
  (Finset.range n).biUnion fun j => ask p.2 (heard ask reply j p)

/-- **Asking one question after another only looks.** Each question shows some answers, chosen in view
of all earlier replies, and the reply depends on the rewards of the answers shown and on nothing else
about the rewards. Whatever is decided from the replies satisfies `SeesOnly`. -/
public theorem seesOnly_session [DecidableEq ι] {B : Type*} {ask : S → List Y → Finset ι}
    {reply : S → List Y → (ι → ℝ) → Y}
    (h : ∀ s l x y, (∀ i ∈ ask s l, x i = y i) → reply s l x = reply s l y)
    (n : ℕ) (decide : S → List Y → B) :
    SeesOnly (shown ask reply n) fun p => decide p.2 (heard ask reply n p) := by
  intro x y s hxy
  have key : ∀ j ≤ n, heard ask reply j (y, s) = heard ask reply j (x, s) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      simp only [heard, ih]
      rw [h s _ y x fun i hi => (hxy i ?_).symm]
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega), hi⟩
  refine ⟨?_, by simp only [key n le_rfl]⟩
  refine Finset.biUnion_congr rfl fun j hj => ?_
  simp only [key j (Finset.mem_range.1 hj).le]

/-- At most `b` answers per question make at most `n * b` in all. -/
public theorem card_shown_le [DecidableEq ι] {ask : S → List Y → Finset ι}
    {reply : S → List Y → (ι → ℝ) → Y} {b : ℕ} (hb : ∀ s l, (ask s l).card ≤ b) (n : ℕ)
    (p : (ι → ℝ) × S) : (shown ask reply n p).card ≤ n * b := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ => hb _ _).trans ?_)
  simp

end Session

end AISafetyAtlas.Goodhart.FeedbackLimit

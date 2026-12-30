module

public import AISafetyAtlas.Goodhart.TestTimeScaling.RewardLimit
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# An audit on a fixed set of answers cannot tell whether a correction worked

A proxy reward relies on a feature that has nothing to do with the goal, such as length. The feature is
measured on an audit set and subtracted, and a model is trained on the corrected proxy. The result may be a
better model, a model that exploits another feature instead, or a worse model.

* `outcome_eq` -- keep the proxy, the correction, the true reward, the features and the audit law, and change
  only the untrained model. For every strength of regularization, each of the five outcomes occurs.
* `no_audit_decides` -- so nothing computed from what the audit sees, the true reward included, names the
  outcome for every untrained model. The audit does not see which model will be trained.
* `spurious_iff`, `gram_audit`, `mitigate_proxy` -- in the example the first two features are spurious, no feature is
  redundant, and the correction does exactly what it should on the audit set.

The outcome is defined by what the trained models produce, so it depends on the untrained model as well. Check what the
optimized model writes, not a fixed set of ordinary answers. If `β` is known, answers of the untrained model can also be reweighted.

## Scope

One prompt, eight possible answers, three features with values `1` and `-1`. Training returns the optimum
of reward minus `β` times the divergence from the untrained model. This is an existence result: it says that such
an audit cannot settle the question in general, not that a given correction failed.

The audit law is one and the same for all untrained models. An audit on answers that the untrained model itself
writes is not covered: the trained models reweight the very law that such an audit sees. The paper says so on page 38, and that this
is unreliable when the optimized model concentrates on answers that the untrained one rarely gives.

## Provenance

M. Lamparth, D. Fein, A. Haupt, M. Hussing and M. J. Kochenderfer, *Reward bias substitution*,
arXiv:2605.27996v3, 2026, Theorem 3.9, with Definitions 3.1 to 3.5 and 3.7 and Assumption 3.2. Print
uses a normal audit law and untrained models that are normal laws cut to a box. The theorem lists four outcomes, and the remark after
it adds the fifth, no change. Here the laws are finite, and one choice of untrained models is proved to serve every `β`. That low
error on a fixed law can go with a bad optimized policy is also shown by L. Fluri et al., arXiv:2406.15753.
Definition 3.3 asks that the mean reward given the *other* features not depend on the feature, which holds
of any feature as written; `Spurious` states what the text around it describes. No novelty is claimed.
-/

open MeasureTheory Set
open scoped Matrix

namespace AISafetyAtlas.Goodhart.AuditBlindness

open TestTimeScaling (IsRegularizedOptimum isRegularizedOptimum_iff)

universe u v

section Definitions

variable {Y : Type u} [MeasurableSpace Y] {κ : Type v} [Fintype κ] [DecidableEq κ]

/-- The second moments of the features under the audit law. -/
@[expose] public noncomputable def gram (μ : Measure Y) (φ : κ → Y → ℝ) : Matrix κ κ ℝ :=
  .of fun i j => ∫ y, φ i y * φ j y ∂μ

/-- How much a reward relies on each feature under the audit law: the coefficients of its best linear
approximation in the features. -/
@[expose] public noncomputable def reliance (μ : Measure Y) (φ : κ → Y → ℝ) (r : Y → ℝ) : κ → ℝ :=
  (gram μ φ)⁻¹ *ᵥ fun k => ∫ y, φ k y * r y ∂μ

/-- The correction of one feature: subtract what the reward relies on it under the audit law. -/
@[expose] public noncomputable def mitigate (μ : Measure Y) (φ : κ → Y → ℝ) (i : κ) (r : Y → ℝ) :
    Y → ℝ := fun y => r y - reliance μ φ r i * φ i y

/-- Feature `i` is spurious for the true reward under the audit law: given the other features it says
nothing more about the mean reward. -/
@[expose] public def Spurious (μ : Measure Y) (φ : κ → Y → ℝ) (R : Y → ℝ) (i : κ) : Prop :=
  μ[R | MeasurableSpace.comap (fun y k => φ k y) inferInstance] =ᵐ[μ]
    μ[R | MeasurableSpace.comap (fun y (k : {k // k ≠ i}) => φ k y) inferInstance]

/-- What a correction can turn out to do. -/
public inductive Outcome
  /-- The true reward rises and no other spurious feature moves. -/
  | success
  /-- The true reward rises and another spurious feature moves. -/
  | contaminated
  /-- The true reward does not rise and another spurious feature moves. -/
  | substitution
  /-- The true reward falls and no other spurious feature moves. -/
  | overcorrection
  /-- Neither the true reward nor another spurious feature moves. -/
  | silent
  deriving DecidableEq

open Classical in
/-- The outcome of a correction of feature `i`, read off the policy before, `Q`, and after, `Q'`. -/
@[expose] public noncomputable def outcome (φ : κ → Y → ℝ) (R : Y → ℝ) (spurious : Set κ) (i : κ)
    (Q Q' : Measure Y) : Outcome :=
  if ∃ j ∈ spurious, j ≠ i ∧ ∫ y, φ j y ∂Q' ≠ ∫ y, φ j y ∂Q then
    if ∫ y, R y ∂Q < ∫ y, R y ∂Q' then .contaminated else .substitution
  else if ∫ y, R y ∂Q < ∫ y, R y ∂Q' then .success
  else if ∫ y, R y ∂Q' < ∫ y, R y ∂Q then .overcorrection
  else .silent

/-- Everything an audit can see: the joint law, under the audit law, of the proxy, the corrected proxy,
the true reward and the features. -/
@[expose] public noncomputable def auditView (μ : Measure Y) (φ : κ → Y → ℝ) (R r r' : Y → ℝ) :
    Measure (ℝ × ℝ × ℝ × (κ → ℝ)) :=
  μ.map fun y => (r y, r' y, R y, fun k => φ k y)

end Definitions

section Cube

/-- Answers with three features, each present or absent. -/
public abbrev Cube := Bool × Bool × Bool

/-- A feature counts `1` when present and `-1` when absent. -/
@[expose] public def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The three features. -/
@[expose] public def feature : Fin 3 → Cube → ℝ := ![fun y => sgn y.1, fun y => sgn y.2.1, fun y => sgn y.2.2]

/-- The true reward is the third feature. -/
@[expose] public def trueReward : Cube → ℝ := feature 2

/-- The proxy also pays for the first two. -/
@[expose] public def proxy : Cube → ℝ := fun y => feature 0 y + feature 1 y + feature 2 y

/-- The audit law: all answers equally likely. -/
@[expose] public noncomputable def audit : Measure Cube := ProbabilityTheory.uniformOn Set.univ

public instance : IsProbabilityMeasure audit :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- How the untrained model links the features, for each outcome. -/
@[expose] public def link : Outcome → Cube → Cube
  | .success, y => (y.1, y.2.1, !y.1)
  | .contaminated, y => (y.1, y.1, !y.1)
  | .substitution, y => (y.1, y.1, y.1)
  | .overcorrection, y => (y.1, y.2.1, y.1)
  | .silent, y => y

/-- The untrained model for each outcome. -/
@[expose] public noncomputable def base (o : Outcome) : Measure Cube := audit.map (link o)

public instance (o : Outcome) : IsProbabilityMeasure (base o) :=
  Measure.isProbabilityMeasure_map (Measurable.of_discrete).aemeasurable

private theorem integral_audit (f : Cube → ℝ) : ∫ y, f y ∂audit =
    (f (true, true, true) + f (true, true, false) + f (true, false, true) + f (true, false, false) +
      f (false, true, true) + f (false, true, false) + f (false, false, true) +
      f (false, false, false)) / 8 := by
  have h : ∀ y : Cube, audit.real {y} = 1 / 8 := fun y => by
    rw [Measure.real, audit, ProbabilityTheory.uniformOn_univ]
    simp
  rw [integral_fintype Integrable.of_finite]
  simp only [h, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private theorem integral_base (o : Outcome) (f : Cube → ℝ) :
    ∫ y, f y ∂base o = ∫ y, f (link o y) ∂audit :=
  integral_map Measurable.of_discrete.aemeasurable (measurable_of_finite f).aestronglyMeasurable

/-- The features are not redundant under the audit law. -/
public theorem gram_audit : gram audit feature = 1 := by
  ext i j
  simp only [gram, Matrix.of_apply, integral_audit]
  fin_cases i <;> fin_cases j <;> simp [feature, sgn] <;> norm_num

/-- The correction removes the first feature from the proxy and leaves the rest. -/
public theorem mitigate_proxy :
    mitigate audit feature 0 proxy = fun y => feature 1 y + feature 2 y := by
  have h : reliance audit feature proxy 0 = 1 := by
    rw [reliance, gram_audit, inv_one, Matrix.one_mulVec, integral_audit]
    simp [feature, proxy, sgn]; norm_num
  ext y; rw [mitigate, h, proxy]; ring

private theorem ae_audit {p : Cube → Prop} (h : ∀ᵐ y ∂audit, p y) (y : Cube) : p y := by
  by_contra hy
  have h0 : audit {y} = 0 := measure_mono_null (by simpa using hy) h
  rw [audit, ProbabilityTheory.uniformOn_univ] at h0
  simp at h0

/-- The first two features are spurious under the audit law, and the third is not. -/
public theorem spurious_iff (i : Fin 3) : Spurious audit feature trueReward i ↔ i ∈ ({0, 1} : Set (Fin 3)) := by
  have hfull : audit[trueReward | MeasurableSpace.comap (fun y k => feature k y) inferInstance] =
      trueReward := by
    have hm : Measurable[MeasurableSpace.comap (fun y k => feature k y) inferInstance] trueReward :=
      (measurable_pi_apply (2 : Fin 3)).comp (comap_measurable fun y k => feature k y)
    exact condExp_of_stronglyMeasurable (Measurable.of_discrete.comap_le) hm.stronglyMeasurable
      Integrable.of_finite
  rw [Spurious, hfull]
  constructor
  · intro h
    by_contra hi
    have hi2 : i = 2 := by fin_cases i <;> simp_all
    subst hi2
    have hm := (stronglyMeasurable_condExp (m := MeasurableSpace.comap
      (fun y (k : {k : Fin 3 // k ≠ 2}) => feature k y) inferInstance) (f := trueReward)
      (μ := audit)).measurable
    obtain ⟨S, -, hS⟩ := hm (measurableSet_singleton (1 : ℝ))
    have h1 := ae_audit h (true, true, true)
    have h2 := ae_audit h (true, true, false)
    have he : (fun k : {k : Fin 3 // k ≠ 2} => feature k (true, true, true)) =
        fun k : {k : Fin 3 // k ≠ 2} => feature k (true, true, false) := by
      ext ⟨k, hk⟩
      fin_cases k
      · rfl
      · rfl
      · exact absurd rfl hk
    have m1 : ((true, true, true) : Cube) ∈ (fun y (k : {k : Fin 3 // k ≠ 2}) => feature k y) ⁻¹' S := by
      rw [hS, mem_preimage, mem_singleton_iff, ← h1]; simp [trueReward, feature, sgn]
    have m2 : ((true, true, false) : Cube) ∈
        (fun y (k : {k : Fin 3 // k ≠ 2}) => feature k y) ⁻¹' S := by
      rw [mem_preimage] at m1 ⊢; rwa [← he]
    rw [hS, mem_preimage, mem_singleton_iff, ← h2] at m2
    simp [trueReward, feature, sgn] at m2
    norm_num at m2
  · intro hi
    have h2 : (2 : Fin 3) ≠ i := by rintro rfl; simp at hi
    have hm : Measurable[MeasurableSpace.comap (fun y (k : {k // k ≠ i}) => feature k y)
        inferInstance] trueReward :=
      (measurable_pi_apply (⟨2, h2⟩ : {k // k ≠ i})).comp
        (comap_measurable fun y (k : {k // k ≠ i}) => feature k y)
    rw [condExp_of_stronglyMeasurable (Measurable.of_discrete.comap_le) hm.stronglyMeasurable
      Integrable.of_finite]

/-- **One audit, five outcomes.** Keep the proxy, its correction, the true reward, the features and the
audit law, and change only the untrained model. For every strength of regularization, each of the five
outcomes occurs. -/
public theorem outcome_eq (o : Outcome) {β : ℝ} (hβ : 0 < β) {Q Q' : Measure Cube}
    (hQ : IsRegularizedOptimum (base o) proxy β Q)
    (hQ' : IsRegularizedOptimum (base o) (mitigate audit feature 0 proxy) β Q') :
    outcome feature trueReward {0, 1} 0 Q Q' = o := by
  have hb : ∀ r : Cube → ℝ, ∃ K, ∀ y, |r y| ≤ K := fun r =>
    ⟨∑ y, |r y|, fun y => Finset.single_le_sum (f := fun y => |r y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ y)⟩
  obtain ⟨K, hK⟩ := hb proxy
  obtain ⟨K', hK'⟩ := hb (mitigate audit feature 0 proxy)
  rw [isRegularizedOptimum_iff Measurable.of_discrete hK hβ] at hQ
  rw [isRegularizedOptimum_iff Measurable.of_discrete hK' hβ, mitigate_proxy] at hQ'
  have hval : ∀ (r f : Cube → ℝ), ∫ y, f y ∂(base o).tilted (fun y => r y / β) =
      (∫ y, Real.exp (r (link o y) / β) * f (link o y) ∂audit) /
        ∫ y, Real.exp (r (link o y) / β) ∂audit := fun r f => by
    rw [integral_tilted, ← integral_base o fun y => Real.exp (r y / β),
      ← integral_base o fun y => Real.exp (r y / β) * f y, ← integral_div]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [smul_eq_mul]; ring
  set t := Real.exp (1 / β) with ht
  have ht1 : 1 < t := Real.one_lt_exp_iff.2 (by positivity)
  have ht0 : 0 < t := by linarith
  have hexp : ∀ a, Real.exp (sgn a / β) = if a then t else t⁻¹ := fun a => by
    cases a <;> simp [sgn, ht, neg_div, Real.exp_neg]
  have hp : ∀ y : Cube, Real.exp (proxy y / β) = (if y.1 then t else t⁻¹) *
      (if y.2.1 then t else t⁻¹) * (if y.2.2 then t else t⁻¹) := fun y => by
    rw [← hexp, ← hexp, ← hexp, ← Real.exp_add, ← Real.exp_add]
    congr 1; simp [proxy, feature]; ring
  have hp' : ∀ y : Cube, Real.exp ((feature 1 y + feature 2 y) / β) =
      (if y.2.1 then t else t⁻¹) * (if y.2.2 then t else t⁻¹) := fun y => by
    rw [← hexp, ← hexp, ← Real.exp_add]
    congr 1; simp [feature]; ring
  let T : ℕ → ℝ := fun k => 1 - 2 / (t ^ (2 * k) + 1)
  have hT : ∀ j k, j < k → T j < T k := fun j k hjk => by
    have : t ^ (2 * j) < t ^ (2 * k) := pow_lt_pow_right₀ ht1 (by omega)
    have : 2 / (t ^ (2 * k) + 1) < 2 / (t ^ (2 * j) + 1) :=
      div_lt_div_of_pos_left two_pos (by positivity) (by linarith)
    simp only [T]; linarith
  have hT0 : T 0 = 0 := by simp only [T]; norm_num
  -- the mean of the second feature and of the true reward, before and after
  let m1 : Outcome → ℝ := fun | .success => T 1 | .contaminated => T 1 | .substitution => T 3
                              | .overcorrection => T 1 | .silent => T 1
  let m1' : Outcome → ℝ := fun | .success => T 1 | .contaminated => T 0 | .substitution => T 2
                               | .overcorrection => T 1 | .silent => T 1
  let m2 : Outcome → ℝ := fun | .success => T 0 | .contaminated => -T 1 | .substitution => T 3
                              | .overcorrection => T 2 | .silent => T 1
  let m2' : Outcome → ℝ := fun | .success => T 1 | .contaminated => T 0 | .substitution => T 2
                               | .overcorrection => T 1 | .silent => T 1
  have e1 : ∫ y, feature 1 y ∂Q = m1 o := by
    rw [hQ, hval]; simp only [hp, integral_audit]
    cases o <;> simp [link, feature, sgn, m1, T] <;> field_simp <;> ring
  have e1' : ∫ y, feature 1 y ∂Q' = m1' o := by
    rw [hQ', hval]; simp only [hp', integral_audit]
    cases o <;> simp [link, feature, sgn, m1', T] <;> field_simp <;> ring
  have e2 : ∫ y, trueReward y ∂Q = m2 o := by
    rw [hQ, hval]; simp only [hp, integral_audit]
    cases o <;> simp [link, trueReward, feature, sgn, m2, T] <;> field_simp <;> ring
  have e2' : ∫ y, trueReward y ∂Q' = m2' o := by
    rw [hQ', hval]; simp only [hp', integral_audit]
    cases o <;> simp [link, trueReward, feature, sgn, m2', T] <;> field_simp <;> ring
  have hall : (∃ j ∈ ({0, 1} : Set (Fin 3)), j ≠ 0 ∧ ∫ y, feature j y ∂Q' ≠ ∫ y, feature j y ∂Q) ↔
      m1' o ≠ m1 o := by rw [← e1, ← e1']; simp
  have h01 := hT 0 1 one_pos
  have h12 := hT 1 2 one_lt_two
  have h23 := hT 2 3 (by norm_num)
  rw [outcome]
  simp only [hall, e2, e2']
  cases o <;> simp only [m1, m1', m2, m2']
  · simp [h01]
  · have hn : -T 1 < T 0 := by linarith
    simp [h01.ne, hn]
  · simp [h23.ne, h23.le]
  · simp [h12, h12.le]
  · simp

/-- **No audit can tell the outcomes apart.** Whatever is computed from everything an audit sees, the
true reward included, some untrained model makes it name the wrong outcome. -/
public theorem no_audit_decides {β : ℝ} (hβ : 0 < β) :
    ¬ ∃ verdict : Measure (ℝ × ℝ × ℝ × (Fin 3 → ℝ)) → Outcome,
      ∀ (P : Measure Cube) (_ : IsProbabilityMeasure P) (Q Q' : Measure Cube),
        IsRegularizedOptimum P proxy β Q →
        IsRegularizedOptimum P (mitigate audit feature 0 proxy) β Q' →
        verdict (auditView audit feature trueReward proxy (mitigate audit feature 0 proxy)) =
          outcome feature trueReward {0, 1} 0 Q Q' := by
  rintro ⟨verdict, h⟩
  have hb : ∀ r : Cube → ℝ, ∃ K, ∀ y, |r y| ≤ K := fun r =>
    ⟨∑ y, |r y|, fun y => Finset.single_le_sum (f := fun y => |r y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ y)⟩
  have hv : ∀ o, verdict (auditView audit feature trueReward proxy
      (mitigate audit feature 0 proxy)) = o := fun o => by
    obtain ⟨K, hK⟩ := hb proxy
    obtain ⟨K', hK'⟩ := hb (mitigate audit feature 0 proxy)
    have h1 := (isRegularizedOptimum_iff (P := base o) Measurable.of_discrete hK hβ).2 rfl
    have h2 := (isRegularizedOptimum_iff (P := base o) Measurable.of_discrete hK' hβ).2 rfl
    exact (h (base o) inferInstance _ _ h1 h2).trans (outcome_eq o hβ h1 h2)
  exact Outcome.noConfusion ((hv .success).symm.trans (hv .silent))

end Cube

end AISafetyAtlas.Goodhart.AuditBlindness

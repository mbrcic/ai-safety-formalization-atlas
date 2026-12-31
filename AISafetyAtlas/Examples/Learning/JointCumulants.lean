module

public import AISafetyAtlas.Learning.JointCumulants
public import AISafetyAtlas.Learning.CumulantIndependence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.UniformOn

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Examples: joint cumulants

* `variance_as_cumulant` -- `κ(X, X) = Var X`, with one variable at two positions.
* `independent_pair` -- `κ(X, Y) = Cov(X, Y)` for two independent variables with finite means, whose variances may be infinite.
* `variance_other_positions` -- the variables at other positions do not matter.
* `third_cumulant` -- for a variable of mean `0`, `κ(X, X, X) = E[X³]`.
* `moments_from_cumulants`, `cumulants_determined` -- equation (4) for any random variables, and that it fixes the cumulants.
* `independent_coordinates` -- for two independent coordinates `X` and `Y` of any laws, `κ(X, X, Y) = 0`.
* `gaussian_third` -- a standard normal `Z` has `κ(Z, Z, Z) = 0`.
* `copied_sign_cumulant` -- a family of two copies of a fair sign and a family of one more copy are bounded and not independent, so by
  `CumulantIndependence.indepFun_iff_jointCumulant_eq_zero` some cumulant that takes from both is not `0`.
-/

namespace AISafetyAtlas.Examples.Learning.JointCumulants

open AISafetyAtlas.Learning.JointCumulants MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `κ(X, X)` is the variance of `X`. -/
public theorem variance_as_cumulant [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    jointCumulant μ (fun _ : ℕ => X) {0, 1} = Var[X; μ] := by
  rw [AISafetyAtlas.Learning.JointCumulants.jointCumulant_pair (by norm_num) (hX.integrable one_le_two) (hX.integrable one_le_two) (hX.integrable_mul hX), covariance_self hX.aemeasurable]

/-- **The variances may be infinite**: two independent variables with finite means have `κ(X, Y) = E[XY] − E[X] E[Y] = 0`. -/
public theorem independent_pair [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ) (h : IndepFun X Y μ) :
    jointCumulant μ (fun i : ℕ => if i = 0 then X else Y) {0, 1} = cov[X, Y; μ] ∧ ∫ ω, X ω * Y ω ∂μ = (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ :=
  ⟨by simpa using AISafetyAtlas.Learning.JointCumulants.jointCumulant_pair (Y := fun i : ℕ => if i = 0 then X else Y) (a := 0) (b := 1) (by norm_num) (by simpa using hX) (by simpa using hY) (by simpa using h.integrable_mul hX hY),
    h.integral_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable⟩

/-- A cumulant reads only its own positions: a family that has `X` at `0` and `1` and anything elsewhere has `κ = Var X` there. -/
public theorem variance_other_positions [IsProbabilityMeasure μ] {X W : Ω → ℝ} (hX : MemLp X 2 μ) :
    jointCumulant μ (fun i : ℕ => if i ≤ 1 then X else W) {0, 1} = Var[X; μ] := by
  rw [AISafetyAtlas.Learning.JointCumulants.jointCumulant_congr (Y' := fun _ : ℕ => X) fun p hp => by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp]
  exact variance_as_cumulant hX

/-- For a variable of mean `0`, equation (5) gives `κ(X, X, X) = E[X³]`. -/
public theorem third_cumulant [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (h0 : ∫ ω, X ω ∂μ = 0) :
    jointCumulant μ (fun _ : ℕ => X) {0, 1, 2} = ∫ ω, X ω ^ 3 ∂μ := by
  rw [AISafetyAtlas.Learning.JointCumulants.jointCumulant_triple (by norm_num) (by norm_num) (by norm_num) (hX.integrable one_le_two) (hX.integrable one_le_two) (hX.integrable one_le_two)
    (hX.integrable_mul hX) (hX.integrable_mul hX) (hX.integrable_mul hX), h0]
  simp only [mul_zero, sub_zero]
  congr 1
  funext ω
  ring

/-- **Equation (4)** for any random variables on a probability space. -/
public theorem moments_from_cumulants [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (S : Finset ℕ) :
    ∫ ω, ∏ p ∈ S, Y p ω ∂μ = ∑ Q : Finpartition S, ∏ B ∈ Q.parts, jointCumulant μ Y B :=
  AISafetyAtlas.Learning.JointCumulants.moment_eq_sum_finpartition _ (moment_empty Y) S

/-- A function whose partition sums are the moments is the joint cumulant. -/
public theorem cumulants_determined (Y : ℕ → Ω → ℝ) {g : Finset ℕ → ℝ} (hg : ∀ S, ∫ ω, ∏ p ∈ S, Y p ω ∂μ = partitionSum g S)
    {S : Finset ℕ} (hS : S.Nonempty) : g S = jointCumulant μ Y S :=
  AISafetyAtlas.Learning.JointCumulants.cumulant_unique _ hg hS

/-- The hypothesis of `cumulants_determined` holds: the joint cumulants have the moments as partition sums. -/
public theorem cumulants_partition_sums [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (S : Finset ℕ) :
    ∫ ω, ∏ p ∈ S, Y p ω ∂μ = partitionSum (jointCumulant μ Y) S :=
  AISafetyAtlas.Learning.JointCumulants.moment_eq_sum_partitions _ (moment_empty Y) S

/-- **Independent coordinates.** For `X` and `Y` independent, with any laws, `κ(X, X, Y) = 0`. -/
public theorem independent_coordinates (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    jointCumulant (ν₁.prod ν₂) (fun i (ω : ℝ × ℝ) => if i = 2 then ω.2 else ω.1) ({0, 1} ∪ {2}) = 0 := by
  have h := indepFun_prod (μ := ν₁) (ν := ν₂) (X := fun x : ℝ => fun _ : ({0, 1} : Finset ℕ) => x)
    (Y := fun y : ℝ => fun _ : ({2} : Finset ℕ) => y) (by fun_prop) (by fun_prop)
  have e1 : (fun ω : ℝ × ℝ => (fun x : ℝ => fun _ : ({0, 1} : Finset ℕ) => x) ω.1) =
      fun ω (i : ({0, 1} : Finset ℕ)) => if (i : ℕ) = 2 then ω.2 else ω.1 := by
    funext ω i
    have : (i : ℕ) ≠ 2 := by
      obtain ⟨i, hi⟩ := i
      simp only [mem_insert, mem_singleton] at hi
      simp only
      omega
    simp [this]
  have e2 : (fun ω : ℝ × ℝ => (fun y : ℝ => fun _ : ({2} : Finset ℕ) => y) ω.2) =
      fun ω (i : ({2} : Finset ℕ)) => if (i : ℕ) = 2 then ω.2 else ω.1 := by
    funext ω i
    obtain ⟨i, hi⟩ := i
    rw [mem_singleton] at hi
    subst hi
    simp
  rw [e1, e2] at h
  exact AISafetyAtlas.Learning.JointCumulants.jointCumulant_union_eq_zero (fun p => by split_ifs <;> fun_prop)
    (by decide) h subset_rfl subset_rfl (by simp) (by simp)

/-- **A standard normal has no third cumulant**: `κ(Z, Z, Z) = 0`. -/
public theorem gaussian_third : jointCumulant (gaussianReal 0 1) (fun (_ : ℕ) (x : ℝ) => x) {0, 1, 2} = 0 := by
  have hX : HasGaussianLaw (fun (x : ℝ) (_ : Unit) => x) (gaussianReal 0 1) :=
    IsGaussian.hasGaussianLaw_id.map_fun (ContinuousLinearMap.pi fun _ : Unit => ContinuousLinearMap.id ℝ ℝ)
  exact AISafetyAtlas.Learning.JointCumulants.jointCumulant_gaussian_eq_zero hX (fun _ => ()) (by decide)

/-- A fair sign on two points. -/
@[expose] public noncomputable def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem integral_sign : ∫ b, sign b ∂(uniformOn (Set.univ : Set Bool)) = 0 := by
  rw [integral_fintype]
  · simp only [Fintype.sum_bool, Measure.real, uniformOn_univ, sign, if_true, Bool.false_eq_true, if_false, Measure.count_singleton,
      Fintype.card_bool, smul_eq_mul]
    norm_num
  · exact .of_finite

private theorem integral_sign_sq : ∫ b, sign b * sign b ∂(uniformOn (Set.univ : Set Bool)) = 1 := by
  have : (fun b => sign b * sign b) = fun _ => (1 : ℝ) := by
    funext b
    cases b <;> norm_num [sign]
  rw [this, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- **A family and a copy of one of its variables have a mixed cumulant.** Two copies of a fair sign on one side and a third copy on the
other are bounded and not independent, so some joint cumulant that takes from both families is not `0`. -/
public theorem copied_sign_cumulant :
    ∃ S : Finset ((ℕ × Fin 2) ⊕ (ℕ × Fin 1)), (∃ p, Sum.inl p ∈ S) ∧ (∃ q, Sum.inr q ∈ S) ∧
      jointCumulant (uniformOn (Set.univ : Set Bool))
        (AISafetyAtlas.Learning.CumulantIndependence.copies (fun _ : Fin 2 => sign) (fun _ : Fin 1 => sign)) S ≠ 0 := by
  by_contra hne
  push Not at hne
  have hb : ∀ᵐ b ∂(uniformOn (Set.univ : Set Bool)), |sign b| ≤ 1 := ae_of_all _ fun b => by cases b <;> norm_num [sign]
  have hind := (AISafetyAtlas.Learning.CumulantIndependence.indepFun_iff_jointCumulant_eq_zero
    (X := fun _ : Fin 2 => sign) (Z := fun _ : Fin 1 => sign) (fun _ => (measurable_of_finite _).aemeasurable)
    (fun _ => (measurable_of_finite _).aemeasurable) (C := 1) (fun _ => hb) (fun _ => hb)).2 hne
  have h1 : IndepFun sign sign (uniformOn (Set.univ : Set Bool)) := hind.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
  have := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral h1 (measurable_of_finite _).aestronglyMeasurable
    (measurable_of_finite _).aestronglyMeasurable
  simp only [Pi.mul_apply] at this
  rw [integral_sign_sq, integral_sign, mul_zero] at this
  exact one_ne_zero this

end AISafetyAtlas.Examples.Learning.JointCumulants

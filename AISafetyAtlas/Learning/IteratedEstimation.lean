module

public import AISafetyAtlas.Learning.AccurateEstimates
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

import Mathlib.Tactic

/-!
# Iterated estimation and error orthogonality

Christiano, Hilton, Lincoln, Neyman and Xu ask a heuristic estimator `𝔾(Y | Π)` to behave like a conditional expectation given the
arguments `Π`. Here an estimator gives, for each expression `Y` and each index `i` of a set of arguments, an estimate `G Y i`; a smaller
index is a smaller set of arguments. In print the expressions are written in a language that also has the estimates themselves, and an
estimate is a number. For conditional expectation both are random variables.

* `HasIteratedEstimation` -- Definition 2.1: `𝔾(𝔾(Y | Π) | Π') = 𝔾(Y | Π')` for `Π' ⊆ Π`.
* `HasErrorOrthogonality` -- Definition 2.4: `𝔾((Y − 𝔾(Y | Π)) 𝔾(X | Π₁) | Π₂) = 0` for `Π₁, Π₂ ⊆ Π`.
* `condExp_error_mul_eq_zero` -- **Proposition 2.3, the projection law**: `E[(Y − E[Y | ℋ]) Z | ℋ'] = 0` for every `ℋ`-measurable `Z`
  for which the product is integrable and every `ℋ' ⊆ ℋ`. `condExp_projection_law` is print's form, with `Z = E[X | ℋ]` and `X, Y` square
  integrable.
* `iteratedEstimation_condExp`, `errorOrthogonality_condExp` -- conditional expectation given a growing family of σ-algebras satisfies
  both definitions, so neither asks for the impossible.
* `Accurate'`, `Multiaccurate` -- Definition 3.5: an argument makes `𝔾` `X`-accurate if every larger set of arguments gives an
  `X`-accurate estimate. `multiaccurate_merge` -- the least squares merge of the predictors of the arguments is multiaccurate for all
  of them.

## Scope

The projection law asks only that `Z` be `ℋ`-measurable up to null sets and that `(Y − E[Y | ℋ]) Z` be integrable; print takes
`Z = E[X | ℋ]` with `X, Y` square integrable, on a probability space. Error orthogonality is stated for the expressions of a given
class; for conditional expectation it is the square integrable random variables, and in print it is all expressions. Definition 3.5 asks for a *short* argument; which arguments are
short is a parameter, so print's polynomial length is one instance.

## Provenance

P. Christiano, J. Hilton, A. Lincoln, E. Neyman and M. Xu, *Towards a law of iterated expectations for heuristic estimators*,
arXiv 2410.01290 (2024), Definitions 2.1, 2.4 and 3.5 and Proposition 2.3, pp. 9, 10 and 16, read as images.
-/

namespace AISafetyAtlas.Learning.IteratedEstimation

open MeasureTheory Finset

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Definition 2.1, iterated estimation.** `E` are the expressions and `W` the estimates. `G Y i` is the estimate of `Y` from the arguments `i`, and `code Y i` is the expression for it, which can be estimated in its turn.
`same` says when two estimates count as equal. -/
@[expose] public def HasIteratedEstimation {ι E W : Type*} [LE ι] (same : W → W → Prop) (G : E → ι → W) (code : E → ι → E) : Prop :=
  ∀ (Y : E) (i j : ι), j ≤ i → same (G (code Y i) j) (G Y j)

/-- **Definition 2.4, error orthogonality**, for the expressions `X, Y` of a class `P`. -/
@[expose] public def HasErrorOrthogonality {ι E W : Type*} [LE ι] [Sub E] [Mul E] [Zero W] (same : W → W → Prop) (P : E → Prop) (G : E → ι → W) (code : E → ι → E) : Prop :=
  ∀ X Y, P X → P Y → ∀ i j k : ι, j ≤ i → k ≤ i → same (G ((Y - code Y i) * code X j) k) 0

/-- **Proposition 2.3, the projection law.** For `ℋ' ⊆ ℋ`, the error of `E[Y | ℋ]` times any `ℋ`-measurable `Z` has conditional
expectation `0` given `ℋ'`. -/
public theorem condExp_error_mul_eq_zero {m m' : MeasurableSpace Ω} (hm' : m' ≤ m) (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {Y Z : Ω → ℝ} (hY : Integrable Y μ) (hZ : AEStronglyMeasurable[m] Z μ)
    (hi : Integrable (fun ω => (Y ω - μ[Y | m] ω) * Z ω) μ) :
    μ[fun ω => (Y ω - μ[Y | m] ω) * Z ω | m'] =ᵐ[μ] 0 := by
  have hE : Integrable (Y - μ[Y | m]) μ := hY.sub integrable_condExp
  have h1 : μ[(Y - μ[Y | m]) * Z | m] =ᵐ[μ] μ[Y - μ[Y | m] | m] * Z :=
    condExp_mul_of_aestronglyMeasurable_right hZ hi hE
  have h2 : μ[Y - μ[Y | m] | m] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub hY integrable_condExp m] with ω hω
    rw [hω, Pi.sub_apply, condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp, sub_self,
      Pi.zero_apply]
  have h3 : μ[(Y - μ[Y | m]) * Z | m] =ᵐ[μ] 0 := by
    filter_upwards [h1, h2] with ω a b
    simp [a, b]
  have h4 := condExp_condExp_of_le (μ := μ) (f := (Y - μ[Y | m]) * Z) hm' hm
  show μ[(Y - μ[Y | m]) * Z | m'] =ᵐ[μ] 0
  refine (h4.symm.trans ((condExp_congr_ae h3).trans ?_))
  rw [condExp_zero]

/-- **Print's form of Proposition 2.3**: `X, Y` square integrable on a finite measure space and `Z = E[X | ℋ]`. -/
public theorem condExp_projection_law [IsFiniteMeasure μ] {m m' : MeasurableSpace Ω} (hm' : m' ≤ m) (hm : m ≤ m₀) {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    μ[fun ω => (Y ω - μ[Y | m] ω) * μ[X | m] ω | m'] =ᵐ[μ] 0 := by
  refine condExp_error_mul_eq_zero hm' hm (hY.integrable one_le_two) stronglyMeasurable_condExp.aestronglyMeasurable ?_
  have hE : MemLp (Y - μ[Y | m]) 2 μ := hY.sub (MemLp.condExp (m := m) one_le_two hY)
  exact hE.integrable_mul (MemLp.condExp (m := m) one_le_two hX)

/-- **Conditional expectation satisfies iterated estimation**, given any growing family of σ-algebras below the ambient one. -/
public theorem iteratedEstimation_condExp [IsFiniteMeasure μ] {ι : Type*} [Preorder ι] {m : ι → MeasurableSpace Ω} (hmono : Monotone m)
    (hm : ∀ i, m i ≤ m₀) : HasIteratedEstimation (· =ᵐ[μ] ·) (fun (Y : Ω → ℝ) i => μ[Y | m i]) (fun Y i => μ[Y | m i]) := fun _ i _ hji =>
  condExp_condExp_of_le (hmono hji) (hm i)

/-- **Conditional expectation satisfies error orthogonality** on the square integrable random variables. -/
public theorem errorOrthogonality_condExp [IsFiniteMeasure μ] {ι : Type*} [Preorder ι] {m : ι → MeasurableSpace Ω}
    (hmono : Monotone m) (hm : ∀ i, m i ≤ m₀) :
    HasErrorOrthogonality (· =ᵐ[μ] ·) (fun X : Ω → ℝ => MemLp X 2 μ) (fun Y i => μ[Y | m i]) (fun Y i => μ[Y | m i]) := by
  intro X Y hX hY i j k hji hki
  refine condExp_error_mul_eq_zero (hmono hki) (hm i) (hY.integrable one_le_two)
    (stronglyMeasurable_condExp.mono (hmono hji)).aestronglyMeasurable ?_
  have hE : MemLp (Y - μ[Y | m i]) 2 μ := hY.sub (MemLp.condExp (m := m i) one_le_two hY)
  exact hE.integrable_mul (MemLp.condExp (m := m j) one_le_two hX)

/-! ## Definition 3.5 -/

variable {A : Type*}

/-- **Definition 3.5**: some set of arguments that is short for `X` makes the estimator `G` accurate for the predictor `X`, in that
every larger set of arguments gives an estimate whose error does not correlate with `X`. What counts as short is the parameter
`short`; print asks for a length polynomial in the time to compute `X`. -/
@[expose] public def Accurate' (μ : Measure Ω) (short : (Ω → ℝ) → Finset A → Prop) (Y : Ω → ℝ) (G : Finset A → Ω → ℝ)
    (X : Ω → ℝ) : Prop :=
  ∃ S : Finset A, short X S ∧ ∀ T, S ⊆ T → AccurateEstimates.Accurate μ Y (G T) X

/-- **Definition 3.5**: `G` is `S`-multiaccurate if it is `X`-accurate for every `X ∈ S`. -/
@[expose] public def Multiaccurate (μ : Measure Ω) (short : (Ω → ℝ) → Finset A → Prop) (Y : Ω → ℝ) (G : Finset A → Ω → ℝ)
    (S : Set (Ω → ℝ)) : Prop :=
  ∀ X ∈ S, Accurate' μ short Y G X

/-- **The least squares merge of the predictors is multiaccurate** for the predictors of all arguments, under any notion of short
for which one argument is short for its own predictor: the argument `π` alone makes it accurate for `X π`. -/
public theorem multiaccurate_merge {short : (Ω → ℝ) → Finset A → Prop} {Y : Ω → ℝ} (hY : MemLp Y 2 μ) {X : A → Ω → ℝ}
    (hX : ∀ π, MemLp (X π) 2 μ) (hshort : ∀ π, short (X π) {π})
    {G : Finset A → Ω → ℝ} (h : ∀ S : Finset A, AccurateEstimates.LeastSquares μ Y (fun π : S => X π) (G S)) :
    Multiaccurate μ short Y G (Set.range X) := by
  classical
  rintro _ ⟨π, rfl⟩
  exact ⟨{π}, hshort π, fun T hT => (AccurateEstimates.merge_accurate hY hX h hT).1 π (hT (mem_singleton_self π))⟩

end AISafetyAtlas.Learning.IteratedEstimation

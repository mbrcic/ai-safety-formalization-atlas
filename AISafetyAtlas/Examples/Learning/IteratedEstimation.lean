module

public import AISafetyAtlas.Learning.IteratedEstimation
public import Mathlib.Algebra.MvPolynomial.Monad

import Mathlib.Tactic

/-!
# Examples: iterated estimation and error orthogonality

* `centred_error` -- the projection law for an integrable `Y` that need not be square integrable, with the trivial σ-algebra and a
  constant `Z`, outside print's square integrable case.
* `projection_law_trivial` -- print's form at the trivial σ-algebra.
* `two_stage` -- conditional expectation given the trivial σ-algebra, then everything, satisfies both definitions.
* `zero_until_known` -- so does an estimator that takes a polynomial in unknown numbers and gives a number, where an unknown counts as `0` until an argument tells its value.
* `exists_multiaccurate` -- for every square integrable `Y` and predictors, some estimator is multiaccurate for all of them.
-/

namespace AISafetyAtlas.Examples.Learning.IteratedEstimation

open MeasureTheory

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The projection law beyond `L²`**: for any integrable `Y` and constant `c`, the error of the mean times `c` has conditional
expectation `0` given nothing. -/
public theorem centred_error [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Integrable Y μ) (c : ℝ) :
    μ[fun ω => (Y ω - μ[Y | ⊥] ω) * c | ⊥] =ᵐ[μ] 0 :=
  AISafetyAtlas.Learning.IteratedEstimation.condExp_error_mul_eq_zero le_rfl bot_le hY aestronglyMeasurable_const
    ((hY.sub integrable_condExp).mul_const c)

/-- **Print's form** at the trivial σ-algebra. -/
public theorem projection_law_trivial [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    μ[fun ω => (Y ω - μ[Y | ⊥] ω) * μ[X | ⊥] ω | ⊥] =ᵐ[μ] 0 :=
  AISafetyAtlas.Learning.IteratedEstimation.condExp_projection_law le_rfl bot_le hX hY

/-- Nothing at stage `0`, everything afterwards. -/
@[expose, instance_reducible] public def stages (m₀ : MeasurableSpace Ω) (i : ℕ) : MeasurableSpace Ω := if i = 0 then ⊥ else m₀

private theorem stages_mono : Monotone (stages m₀) := fun i j h => by
  unfold stages; split_ifs <;> first | exact le_rfl | exact bot_le | omega

/-- **Conditional expectation in two stages satisfies both definitions.** -/
public theorem two_stage [IsProbabilityMeasure μ] :
    AISafetyAtlas.Learning.IteratedEstimation.HasIteratedEstimation (· =ᵐ[μ] ·) (fun (Y : Ω → ℝ) i => μ[Y | stages m₀ i])
        (fun Y i => μ[Y | stages m₀ i]) ∧
      AISafetyAtlas.Learning.IteratedEstimation.HasErrorOrthogonality (· =ᵐ[μ] ·) (fun X : Ω → ℝ => MemLp X 2 μ)
        (fun Y i => μ[Y | stages m₀ i]) (fun Y i => μ[Y | stages m₀ i]) :=
  have hm : ∀ i, stages m₀ i ≤ m₀ := fun i => by unfold stages; split_ifs <;> first | exact bot_le | exact le_rfl
  ⟨AISafetyAtlas.Learning.IteratedEstimation.iteratedEstimation_condExp stages_mono hm,
    AISafetyAtlas.Learning.IteratedEstimation.errorOrthogonality_condExp stages_mono hm⟩

/-- The estimate of an expression in unknown numbers, a polynomial. An argument tells the value `a n` of the unknown `n`. Every unknown without an argument counts as `0`. -/
@[expose] public noncomputable def zeroUntilKnown (a : ℕ → ℝ) (Y : MvPolynomial ℕ ℝ) (S : Finset ℕ) : ℝ := MvPolynomial.eval (fun n => if n ∈ S then a n else 0) Y

/-- The expression for this estimate: `0` in place of the unknowns without an argument. It still has the other unknowns in it. -/
@[expose] public noncomputable def zeroOthers (Y : MvPolynomial ℕ ℝ) (S : Finset ℕ) : MvPolynomial ℕ ℝ := MvPolynomial.bind₁ (fun n => if n ∈ S then MvPolynomial.X n else 0) Y

/-- **An estimator as in print satisfies both definitions, for all expressions**: it takes an expression and gives a number, with no probability, and its estimate is an expression that can be estimated in its turn. -/
public theorem zero_until_known (a : ℕ → ℝ) :
    AISafetyAtlas.Learning.IteratedEstimation.HasIteratedEstimation (· = ·) (zeroUntilKnown a) zeroOthers ∧
      AISafetyAtlas.Learning.IteratedEstimation.HasErrorOrthogonality (· = ·) (fun _ => True) (zeroUntilKnown a) zeroOthers := by
  have key (Y : MvPolynomial ℕ ℝ) (S T : Finset ℕ) (h : T ⊆ S) : zeroUntilKnown a (zeroOthers Y S) T = zeroUntilKnown a Y T := by
    rw [zeroUntilKnown, zeroOthers, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
    change MvPolynomial.eval₂Hom _ _ _ = MvPolynomial.eval₂Hom _ _ _
    congr 2
    funext n
    by_cases hS : n ∈ S
    · simp [hS]
    · have hT : n ∉ T := fun hT => hS (h hT)
      simp [hS, hT]
  refine ⟨fun Y S T h => key Y S T h, fun X Y _ _ S T U _ h => ?_⟩
  have := key Y S U h
  simp only [zeroUntilKnown] at this ⊢
  rw [map_mul, map_sub, this, sub_self, zero_mul]

/-- **Some estimator is multiaccurate for all predictors**, with "short" meaning at most one argument: the least squares merge of the
predictors of the arguments. -/
public theorem exists_multiaccurate {A : Type*} {Y : Ω → ℝ} (hY : MemLp Y 2 μ) {X : A → Ω → ℝ} (hX : ∀ π, MemLp (X π) 2 μ) :
    ∃ G : Finset A → Ω → ℝ,
      AISafetyAtlas.Learning.IteratedEstimation.Multiaccurate μ (fun _ S => S.card ≤ 1) Y G (Set.range X) := by
  choose G hG using fun S : Finset A => AISafetyAtlas.Learning.AccurateEstimates.exists_leastSquares μ Y fun π : S => X π
  exact ⟨G, AISafetyAtlas.Learning.IteratedEstimation.multiaccurate_merge hY hX (fun π => by simp) hG⟩

end AISafetyAtlas.Examples.Learning.IteratedEstimation

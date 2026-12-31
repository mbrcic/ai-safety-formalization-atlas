module

public import AISafetyAtlas.Learning.CumulantPropagation
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Examples: cumulant propagation

* `standardInputs`, `inputs_law`, `inputs_indep` -- independent standard normal inputs `z₀, z₁, …`, as the product of Gaussians.
* `square` -- on the circuit `z₀ · z₀`, cumulant propagation with every tuple kept estimates the output as `E[z₀²] = 1`.
-/

namespace AISafetyAtlas.Examples.Learning.CumulantPropagation

open AISafetyAtlas.Learning.CovariancePropagation AISafetyAtlas.Learning.CumulantPropagation MeasureTheory ProbabilityTheory

/-- Independent standard normal inputs: the product of standard Gaussians on `ℕ → ℝ`. -/
public noncomputable def standardInputs : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

public instance : IsProbabilityMeasure standardInputs := by
  unfold standardInputs
  infer_instance

public theorem inputs_law (i : ℕ) : HasLaw (fun ω : ℕ → ℝ => ω i) (gaussianReal 0 1) standardInputs :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩

public theorem inputs_indep : iIndepFun (fun i (ω : ℕ → ℝ) => ω i) standardInputs :=
  iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id

/-- The circuit `z₀ · z₀`. -/
public def squareCircuit : List Wire := [.input 0, .mul 0 0]

/-- **Cumulant propagation on `z₀ · z₀`.** With every tuple kept it estimates the output as `1`, the mean of `z₀²`: the product rule
gives `κ(z₀, z₀) + κ(z₀) κ(z₀) = 1 + 0`. -/
public theorem square : estimate Set.univ squareCircuit {(1, 0)} = 1 := by
  rw [AISafetyAtlas.Learning.CumulantPropagation.estimate_univ (μ := standardInputs) (Z := fun ω i => ω i) inputs_law inputs_indep
    (fun k a b h => by
      rcases k with _ | _ | k <;> rcases h with h | h <;> (try simp [Wire.at, squareCircuit] at h ⊢)
      all_goals omega)
    (fun k k' i hk hk' => by
      rcases k with _ | _ | k <;> rcases k' with _ | _ | k' <;> simp [Wire.at, squareCircuit] at hk hk' ⊢)]
  have hv : ∀ ω : ℕ → ℝ, value squareCircuit ω 2 1 = ω 0 * ω 0 := fun ω => by
    simp [value, Wire.at, squareCircuit, Wire.eval]
  simp only [hv]
  have hL2 : MemLp (fun ω : ℕ → ℝ => ω 0) 2 standardInputs := (inputs_law 0).hasGaussianLaw.memLp_two
  have hc := covariance_eq_sub hL2 hL2
  rw [covariance_self hL2.aemeasurable, (inputs_law 0).variance_eq, variance_id_gaussianReal, (inputs_law 0).integral_eq,
    integral_id_gaussianReal] at hc
  simp only [Pi.mul_apply] at hc
  push_cast at hc
  linarith

end AISafetyAtlas.Examples.Learning.CumulantPropagation

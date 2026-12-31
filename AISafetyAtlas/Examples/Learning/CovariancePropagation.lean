module

public import AISafetyAtlas.Learning.CovariancePropagation

import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Examples: mean and covariance propagation

* `figure` -- the circuit of Figures 6 and 7: `(1 + z₁)(1 + z₂) + (1 + z₂)(z₁ + z₂)`.
* `figure_six` -- mean propagation estimates its output as `1`.
* `figure_seven` -- covariance propagation estimates it as `2`, and so does sparse propagation that keeps only the two covariances print's figure marks
  with the variance of `z₂`, in at most `12` steps. `figure_with_all_pairs`: an argument with every pair gives `2` too.
* `sum_of_inputs` -- on `z₁ + z₂ + 3` mean propagation is exact for any inputs with mean `0`.
-/

namespace AISafetyAtlas.Examples.Learning.CovariancePropagation

open AISafetyAtlas.Learning.CovariancePropagation MeasureTheory

/-- The circuit of Figures 6 and 7, positions from `0`: the constant `1`, the inputs `z₁` and `z₂`, the sums `1 + z₁`, `1 + z₂`, `z₁ + z₂`, the products
`(1 + z₁)(1 + z₂)` and `(1 + z₂)(z₁ + z₂)`, and their sum. -/
public def figure : List Wire :=
  [.const 1, .input 1, .input 2, .add 0 1, .add 0 2, .add 1 2, .mul 3 4, .mul 4 5, .add 6 7]

/-- **Figure 6.** Mean propagation gives every wire print's red estimate, and `1` for the output. -/
public theorem figure_six : (List.range 9).map (means figure 9) = [1, 0, 0, 1, 1, 0, 1, 0, 1] ∧ estimate ∅ figure = 1 := by
  refine ⟨?_, ?_⟩
  · simp [means, figure, Wire.at, Wire.mean, List.range_succ]
  · rw [AISafetyAtlas.Learning.CovariancePropagation.estimate_empty]
    simp [means, figure, Wire.at, Wire.mean]

/-- The chain of Figure 7's caption: the variance of `z₂`, its covariance with `1 + z₂`, and that of `1 + z₂` with `z₁ + z₂`. The figure marks the last
two; without the first, sparse propagation takes the variance of `z₂` as `0`. -/
public def marked : Finset (ℕ × ℕ) := {(2, 2), (2, 4), (4, 5)}

/-- **Figure 7.** Keeping only the three covariances of the caption's chain, sparse propagation estimates the output as `2`, as covariance propagation
does, in at most `9 + 3` steps; mean propagation gives `1`. -/
public theorem figure_seven :
    estimate marked figure = 2 ∧ fullEstimate figure = 2 ∧ (run marked figure figure.length).time ≤ 12 := by
  have hm : estimate marked figure = 2 := by
    simp [estimate, state, step, figure, Wire.at, Wire.meanC, Wire.covC, cov, kept, marked]
    norm_num
  have hf : fullEstimate figure = 2 := by
    simp [fullEstimate, estimate, state, step, figure, Wire.at, Wire.meanC, Wire.covC, cov, kept, allPairs]
    norm_num
  refine ⟨hm, hf, ?_⟩
  have := (AISafetyAtlas.Learning.CovariancePropagation.run_time_le marked figure).2
  simpa [figure, marked] using this

/-- The program for Figure 7 takes exactly `12` steps: one for each of the nine wires and one for each of the three kept covariances. -/
public theorem figure_seven_steps : (run marked figure 9).time = 12 := by
  rw [(AISafetyAtlas.Learning.CovariancePropagation.run_eq marked figure 9).2]
  decide

/-- An argument that holds every pair of wires gives the estimate of covariance propagation, whatever else it holds. -/
public theorem figure_with_all_pairs : estimate (marked ∪ allPairs 9) figure = 2 := by
  rw [AISafetyAtlas.Learning.CovariancePropagation.estimate_eq_full figure fun k hk j hj => by
    simp only [figure, List.length_cons, List.length_nil] at hk
    simp [allPairs]; omega, figure_seven.2.1]

/-- The circuit `z₁ + z₂ + 3`. -/
public def sumCircuit : List Wire := [.input 1, .input 2, .add 0 1, .const 3, .add 2 3]

/-- **Mean propagation is exact on `z₁ + z₂ + 3`** for any integrable inputs with mean `0`, on any probability space. -/
public theorem sum_of_inputs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℕ → ℝ}
    (hi : ∀ i, Integrable (fun ω => Z ω i) μ) (hm : ∀ i, ∫ ω, Z ω i ∂μ = 0) :
    ∫ ω, value sumCircuit (Z ω) 5 4 ∂μ = 3 := by
  have h := (AISafetyAtlas.Learning.CovariancePropagation.means_exact (C := sumCircuit) hi hm
    (fun k a b => by unfold Wire.at sumCircuit; rcases k with _ | _ | _ | _ | _ | k <;> simp)
    (fun k a b hw => by
      unfold Wire.at sumCircuit at hw; rcases k with _ | _ | _ | _ | _ | k <;> simp at hw <;> omega) 4).2
  rw [h]
  simp [means, sumCircuit, Wire.at, Wire.mean]

end AISafetyAtlas.Examples.Learning.CovariancePropagation

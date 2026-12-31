module

public import AISafetyAtlas.Learning.CovarianceSketch
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Examples: a short message for all covariances

* `deep_linear` -- the covariances of the outputs of a deep linear network with any weights, for random inputs.
* `equal_tails` -- the bound on the tails is reached.
-/

namespace AISafetyAtlas.Examples.Learning.CovarianceSketch

open AISafetyAtlas.Learning.CovarianceSketch MeasureTheory Matrix Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **A deep linear network, with any weights.** The inputs `x i` have second moments `1` and mean products `0`, and `N` outputs come from the product `W` of the layers. For each length `m` there is a message, made from the weights alone, that answers each
question for a mean product of two outputs. The mean squared errors over all pairs of outputs add up over all lengths to at most half the square of the mean square of one output. -/
public theorem deep_linear {d N : ℕ} {x : Ω → Fin d → ℝ} (hx : ∀ i, MemLp (fun ω => x ω i) 2 μ) (cov : ∀ i j, ∫ ω, x ω i * x ω j ∂μ = if i = j then 1 else 0) (layers : List (Matrix (Fin d) (Fin d) ℝ)) (last : Matrix (Fin N) (Fin d) ℝ) :
    ∃ X Y : ∀ m, Matrix (Fin N) (Fin m) ℝ, ∀ M, ∑ m ∈ range M, (∑ a, ∑ b, (∫ ω, ((last * layers.prod) *ᵥ x ω) a * ((last * layers.prod) *ᵥ x ω) b ∂μ - X (m + 1) a ⬝ᵥ Y (m + 1) b) ^ 2) / N ^ 2 ≤
      ((∑ a, ∫ ω, ((last * layers.prod) *ᵥ x ω) a ^ 2 ∂μ) / N) ^ 2 / 2 := by
  set W := last * layers.prod
  have c (a b : Fin N) : ∫ ω, (W *ᵥ x ω) a * (W *ᵥ x ω) b ∂μ = (W * Wᴴ) a b := by
    simp only [Matrix.mulVec, dotProduct, sum_mul_sum]
    have int (i j : Fin d) : Integrable (fun ω => W a i * x ω i * (W b j * x ω j)) μ := by
      have := ((hx i).integrable_mul (hx j)).const_mul (W a i * W b j)
      exact this.congr (.of_forall fun ω => by simp only [Pi.mul_apply]; ring)
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int i j, Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => int i j]
    have e (j : Fin d) : ∫ ω, W a i * x ω i * (W b j * x ω j) ∂μ = W a i * W b j * if i = j then 1 else 0 := by
      rw [← cov, ← integral_const_mul]; congr 1; funext ω; ring
    simp [e]
  obtain ⟨X, Y, h⟩ := exists_messages (Matrix.posSemidef_self_mul_conjTranspose W)
  refine ⟨X, Y, fun M => ?_⟩
  have := h M
  simp only [pairError, Fintype.card_fin] at this
  simp only [sq ((W *ᵥ _) _), c]
  refine this.trans ?_
  have p : 0 ≤ ∑ a, ∑ b, (W * Wᴴ) a b ^ 2 := by positivity
  rw [div_pow, div_div, mul_comm ((N : ℝ) ^ 2) 2]
  exact div_le_div_of_nonneg_right (by simp only [Matrix.trace, Matrix.diag]; linarith) (by positivity)

/-- For three equal numbers the tails are `2` and `1`, and the bound is `(9 - 3) / 2`. -/
public theorem equal_tails : ∑ m ∈ range 2, ∑ i : Fin 3 with m + 1 ≤ i.val, (1 : ℝ) ^ 2 = 3 ∧ ∀ M, ∑ m ∈ range M, ∑ i : Fin 3 with m + 1 ≤ i.val, (1 : ℝ) ^ 2 ≤ 3 := by
  refine ⟨?_, fun M => (sum_tails_le (σ := fun _ : Fin 3 => (1 : ℝ)) (fun _ => zero_le_one) antitone_const M).trans (by norm_num)⟩
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one]
  have : (∑ m ∈ range 2, #{i : Fin 3 | m + 1 ≤ i.val}) = 3 := by decide
  exact_mod_cast this

end AISafetyAtlas.Examples.Learning.CovarianceSketch

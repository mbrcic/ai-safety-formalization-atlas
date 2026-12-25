module

public import PaperLib.Compat.FullSimplex

/-!
# The interior of the full-dimensional standard simplex

Excerpt of `PaperLib.LinearAlgebra.AffineSpace.SimplexChart`: the explicit interior of
`TauCeti.fullSimplex`. Statements are unchanged. The affine charts of simplices are left out.
-/

@[expose] public section

namespace TauCeti

/-- For every $k \in \mathbb{N}$, the interior of `TauCeti.fullSimplex` consists of all vectors
$\alpha \in \mathbb{R}^k$ with strictly positive coordinates whose sum is strictly less than $1$. -/
theorem interior_fullSimplex (k : ℕ) :
    interior (fullSimplex k) = {α | (∀ i, 0 < α i) ∧ ∑ i, α i < 1} := by
  have hpre : fullSimplex k =
      (EuclideanSpace.equiv (Fin k) ℝ) ⁻¹' coordinateSimplex (Fin k) := by
    ext α
    simp only [mem_fullSimplex_iff, Set.mem_preimage, mem_coordinateSimplex]
    rfl
  have hint :=
    (EuclideanSpace.equiv (Fin k) ℝ).toHomeomorph.preimage_interior (coordinateSimplex (Fin k))
  rw [ContinuousLinearEquiv.coe_toHomeomorph] at hint
  rw [hpre, ← hint, interior_coordinateSimplex]
  rfl

/-- A point $\alpha \in \mathbb{R}^k$ belongs to the interior of `TauCeti.fullSimplex` if and only
if $\alpha_i > 0$ for all $i$ and $\sum_{i=0}^{k-1} \alpha_i < 1$. -/
@[simp, grind =]
theorem mem_interior_fullSimplex_iff {k : ℕ} {α : EuclideanSpace ℝ (Fin k)} :
    α ∈ interior (fullSimplex k) ↔ (∀ i, 0 < α i) ∧ ∑ i, α i < 1 := by
  rw [interior_fullSimplex, Set.mem_ofPred_eq]

end TauCeti

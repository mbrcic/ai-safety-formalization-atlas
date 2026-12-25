
module

public import Mathlib.MeasureTheory.Measure.Real

/-!
# Confidence regions

An excerpt of the upstream module of the same name; see `PROVENANCE.md`. The declarations below are
the ones used in this repository, with upstream's text.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- A data-dependent parameter subset $C : \mathrm{Sample} \to \mathcal{P}(\mathrm{Param})$ is a
$(1 - \alpha)$-confidence region on $\Theta_0 \subseteq \mathrm{Param}$ under a family of sampling
measures $(P_X(\theta))_{\theta \in \mathrm{Param}}$ if $C(x) \subseteq \Theta_0$ for all $x$ and
$1 - \alpha \le (P_X(\theta))^{\mathrm{r}}(\{x \mid \theta \in C(x)\})$ for every
$\theta \in \Theta_0$. -/
def IsConfidenceRegion {Sample Param : Type*} [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (Θ₀ : Set Param) (C : Sample → Set Param) (α : ℝ) : Prop :=
  (∀ x, C x ⊆ Θ₀) ∧ ∀ θ ∈ Θ₀, 1 - α ≤ (P_X θ).real {x : Sample | θ ∈ C x}

/-- Definitional unfolding of `ProbabilityTheory.IsConfidenceRegion`. -/
lemma isConfidenceRegion_def {Sample Param : Type*} [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (Θ₀ : Set Param) (C : Sample → Set Param) (α : ℝ) :
    IsConfidenceRegion P_X Θ₀ C α =
      ((∀ x, C x ⊆ Θ₀) ∧ ∀ θ ∈ Θ₀, 1 - α ≤ (P_X θ).real {x : Sample | θ ∈ C x}) := rfl

/-- Characterization of `ProbabilityTheory.IsConfidenceRegion` by target-set containment and
uniform coverage probability. -/
@[simp, grind =] lemma isConfidenceRegion_iff {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ₀ : Set Param} {C : Sample → Set Param} {α : ℝ} :
    IsConfidenceRegion P_X Θ₀ C α ↔
      (∀ x, C x ⊆ Θ₀) ∧ ∀ θ ∈ Θ₀, 1 - α ≤ (P_X θ).real {x : Sample | θ ∈ C x} := Iff.rfl

/-- Every realization `C x` of a confidence region on `Θ₀` is contained in `Θ₀`. -/
lemma IsConfidenceRegion.subset {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ₀ : Set Param} {C : Sample → Set Param} {α : ℝ}
    (h : IsConfidenceRegion P_X Θ₀ C α) (x : Sample) : C x ⊆ Θ₀ := h.1 x

/-- A $(1 - \alpha)$-confidence region on `Θ₀` covers every parameter $\theta \in \Theta_0$ with
sampling probability at least $1 - \alpha$. -/
lemma IsConfidenceRegion.measureReal_mem_ge {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ₀ : Set Param} {C : Sample → Set Param} {α : ℝ}
    (h : IsConfidenceRegion P_X Θ₀ C α) {θ : Param} (hθ : θ ∈ Θ₀) :
    1 - α ≤ (P_X θ).real {x : Sample | θ ∈ C x} := h.2 θ hθ

end ProbabilityTheory

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.MachineLearning.PACLearning.VCDimension

/-! # Shattering through a map

Excerpt of the upstream file of the same name; see `vendor/Cslib/PROVENANCE.md`.
-/

public section

open Set

namespace Cslib.MachineLearning.PACLearning

variable {ι κ α : Type*}

/-! ### Shattering through a map -/

/-- If the precomposed class `{g ∘ φ | g ∈ G}` shatters `W`, then `φ` is injective on `W`: two
points of `W` with the same image receive the same label from every concept of the class, so no
concept separates them. -/
theorem SetShatters.injOn_of_comp {G : ConceptClass κ Bool} {φ : ι → κ} {W : Set ι}
    (hW : SetShatters ((fun g => g ∘ φ) '' G) W) : InjOn φ W := by
  intro i hi j hj hij
  by_contra hne
  obtain ⟨_, ⟨g, -, rfl⟩, hg⟩ := hW {i} (singleton_subset_iff.2 hi)
  have hgi : g (φ i) = true := by
    have : i ∈ (g ∘ φ) ⁻¹' {true} ∩ W := hg ▸ mem_singleton i
    exact this.1
  have hgj : j ∈ (g ∘ φ) ⁻¹' {true} ∩ W := ⟨show g (φ j) = true from hij ▸ hgi, hj⟩
  exact hne (hg ▸ hgj : j ∈ ({i} : Set ι)).symm

/-- If the precomposed class `{g ∘ φ | g ∈ G}` shatters `W`, then `G` shatters `φ '' W`. -/
theorem SetShatters.image_of_comp {G : ConceptClass κ Bool} {φ : ι → κ} {W : Set ι}
    (hW : SetShatters ((fun g => g ∘ φ) '' G) W) : SetShatters G (φ '' W) := by
  intro V hV
  obtain ⟨_, ⟨g, hg, rfl⟩, hgW⟩ := hW (W ∩ φ ⁻¹' V) inter_subset_left
  have key (i : ι) : g (φ i) = true ∧ i ∈ W ↔ i ∈ W ∧ φ i ∈ V := Set.ext_iff.1 hgW i
  refine ⟨g, hg, Set.ext fun k => ⟨?_, fun hk => ?_⟩⟩
  · rintro ⟨hgk, i, hi, rfl⟩
    exact ((key i).1 ⟨hgk, hi⟩).2
  · obtain ⟨i, hi, rfl⟩ := hV hk
    exact ⟨((key i).2 ⟨hi, hk⟩).1, i, hi, rfl⟩

/-- A bound on the finite sets shattered by `G` bounds the finite sets shattered by the precomposed
class `{g ∘ φ | g ∈ G}`. -/
theorem SetShatters.card_le_of_comp {G : ConceptClass κ Bool} {d : ℕ}
    (hG : ∀ V : Finset κ, SetShatters G ↑V → V.card ≤ d) {φ : ι → κ} {W : Finset ι}
    (hW : SetShatters ((fun g => g ∘ φ) '' G) ↑W) : W.card ≤ d := by
  classical
  rw [← Finset.card_image_of_injOn hW.injOn_of_comp]
  exact hG _ (by simpa only [Finset.coe_image] using hW.image_of_comp)

end Cslib.MachineLearning.PACLearning

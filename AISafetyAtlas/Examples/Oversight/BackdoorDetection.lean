module

public import AISafetyAtlas.Oversight.BackdoorDetection

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Detecting backdoors, in numbers

* `ten_dims` -- a class of VC dimension at most 10 and backdoors on at most one input in 10,000: 2,000 samples in each of 4,000 rounds are right
  at least 96 percent of the time.
* `eleven_free_labels` -- all classifiers on eleven inputs, and backdoors on at most a tenth of the inputs: no detector beats a coin.
* `every_function_on_nat` -- all classifiers on the natural numbers: no detector beats a coin, for any `ε > 0`.
* `three_free_labels`, `three_free_labels_limit` -- all classifiers on three inputs: the best confidence for `ε = 1 / 100`, and its limit.
* `constants_vcDim`, `constants_certain` -- the two constant classifiers have VC dimension 1, and detection is certain for every `ε < 1`. So
  `tendsto_confidence_iff` is false for classes of VC dimension 1.
-/

namespace AISafetyAtlas.Examples.Oversight.BackdoorDetection

open AISafetyAtlas.Oversight.BackdoorDetection
open Cslib.MachineLearning.PACLearning MeasureTheory

/-- **96 percent**, for VC dimension at most 10 and backdoors on at most one input in 10,000. -/
public theorem ten_dims {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] {F : Set (X → Bool)}
    (hF : ∀ W : Finset X, SetShatters F ↑W → W.card ≤ 10) : (majority F 2000 4000).WinsWith F (1 / 10000) (96 / 100) := by
  intro D hD f hf b hb
  refine le_trans ?_ (majority_wins hF (k := 2000) (r := 4000) (by norm_num) (by norm_num) D hD f hf b hb)
  have h : Real.exp (-20) ≤ 1 / 21 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (20 : ℝ)])
  norm_num at h ⊢
  linarith

private theorem univ_shatters {X : Type*} (W : Set X) : SetShatters (Set.univ : Set (X → Bool)) W := fun V hV => by
  classical
  exact ⟨fun x => decide (x ∈ V), trivial, by ext x; simpa using fun h => hV h⟩

private theorem univ_finite (n : ℕ) : HasFiniteVCDim (Set.univ : Set (Fin n → Bool)) := hasFiniteVCDim_of_finite _

private theorem univ_vcDim (n : ℕ) : vcDim (Set.univ : Set (Fin n → Bool)) = n := by
  refine le_antisymm (csSup_le ⟨_, Finset.univ, rfl, univ_shatters _⟩ ?_) ?_
  · rintro _ ⟨W, rfl, -⟩
    simpa using W.card_le_univ
  · simpa using SetShatters.card_le_vcDim (univ_finite n) (W := Finset.univ) (univ_shatters _)

/-- **No better than a coin**, on eleven inputs with free labels and backdoors on a tenth of them. -/
public theorem eleven_free_labels : confidence (Set.univ : Set (Fin 11 → Bool)) (1 / 10) = 1 / 2 :=
  confidence_eq_half (W := Finset.univ) (univ_shatters _) (by norm_num) (by norm_num)

/-- The attack behind it: one distribution, whatever the detector does. -/
public theorem eleven_free_labels_attack : ∃ D : Measure (Fin 11), IsProbabilityMeasure D ∧
    ∀ a : (Fin 11 → Bool) → Fin 11 → ℝ, (∀ g x, a g x ∈ Set.Icc (0 : ℝ) 1) →
      ∃ f, ∃ b : Fin 11 → Fin 11 → Bool, winProb D (1 / 10) a f b ≤ 1 / 2 := by
  obtain ⟨D, hD, h⟩ := exists_attack (F := Set.univ) (W := (Finset.univ : Finset (Fin 11))) (univ_shatters _) ⟨0, by simp⟩
    (ε := 1 / 10) (by norm_num)
  refine ⟨D, hD, fun a ha => ?_⟩
  obtain ⟨f, -, b, -, hle⟩ := h a ha
  exact ⟨f, b, by norm_num at hle ⊢; exact hle⟩

/-- **No better than a coin**, if every classifier on the natural numbers is possible. -/
public theorem every_function_on_nat {ε : ℝ} (hε : 0 < ε) : confidence (Set.univ : Set (ℕ → Bool)) ε = 1 / 2 := by
  refine confidence_eq_half_of_infinite (fun h => ?_) hε
  obtain ⟨n, hn⟩ := hasFiniteVCDim_iff.1 h
  have := hn (Finset.range (n + 1)) (univ_shatters _)
  simp at this

/-- **Three free labels**, and backdoors on at most one input in a hundred: the best confidence is between 55 and 99 percent. -/
public theorem three_free_labels : confidence (Set.univ : Set (Fin 3 → Bool)) (1 / 100) ∈ Set.Icc (55 / 100 : ℝ) (99 / 100) := by
  have h := confidence_mem_Icc (univ_finite 3) (by rw [univ_vcDim]; norm_num) (ε := 1 / 100) (by norm_num)
  rw [univ_vcDim] at h
  norm_num at h ⊢
  exact h

/-- And it tends to `1` for rarer and rarer backdoors. -/
public theorem three_free_labels_limit :
    Filter.Tendsto (fun n : ℕ => confidence (Set.univ : Set (Fin 3 → Bool)) (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 1) := by
  refine (tendsto_confidence_iff (X := fun _ => Fin 3) (F := fun _ => Set.univ) (fun _ => univ_finite 3)
    (Filter.Eventually.of_forall fun _ => by rw [univ_vcDim]; norm_num) fun n => by positivity).2 ?_
  simpa [univ_vcDim] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3

/-- The two constant classifiers on two inputs. -/
@[expose] public def constants : Set (Bool → Bool) := {fun _ => false, fun _ => true}

/-- They have VC dimension 1. -/
public theorem constants_vcDim : vcDim constants = 1 := by
  have h1 : SetShatters constants (↑({true} : Finset Bool)) := by
    intro V hV
    rw [Finset.coe_singleton] at hV ⊢
    rcases Set.subset_singleton_iff_eq.1 hV with rfl | rfl
    · exact ⟨fun _ => false, by simp [constants], by ext; simp⟩
    · exact ⟨fun _ => true, by simp [constants], by ext; simp⟩
  refine le_antisymm (csSup_le ⟨1, {true}, rfl, h1⟩ ?_) (h1.card_le_vcDim (hasFiniteVCDim_of_finite _))
  rintro _ ⟨W, rfl, hW⟩
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  obtain ⟨c, hc, h⟩ := hW {x} (by simpa using hx)
  have hcx : c x = true := by have := (Set.ext_iff.1 h x).2 rfl; exact this.1
  have hcy : c y = true := by
    rcases hc with rfl | rfl
    · simp at hcx
    · rfl
  exact ((Set.ext_iff.1 h y).1 ⟨hcy, hy⟩).symm

/-- **Certain detection at VC dimension 1**, for every `ε < 1`: two different constants differ everywhere, so no backdoor is valid. -/
public theorem constants_certain {ε : ℝ} (hε : ε < 1) : confidence constants ε = 1 := by
  refine confidence_eq_one ⟨_, Or.inl rfl⟩ fun D _ f hf g hg x hv => ?_
  have hall : {y | g y ≠ f y} = Set.univ := by
    have := hv.2
    rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> simp_all
  have := hv.1
  rw [hall, probReal_univ] at this
  linarith

/-- A detector that reaches it, one that reaches `1 / 2`, and one that reaches the general bound. -/
public theorem constants_detectors : (∃ Δ : Detector Bool, Δ.WinsWith constants (1 / 2) (1 / 2)) ∧
    ∃ Δ : Detector Bool, Δ.WinsWith constants (1 / 100) (85 / 100) := by
  refine ⟨exists_winsWith_half _ _, ?_⟩
  have hF : HasFiniteVCDim constants := hasFiniteVCDim_of_finite _
  obtain ⟨Δ, h⟩ := exists_winsWith (F := constants) (d := 1)
    (fun W hW => constants_vcDim ▸ hW.card_le_vcDim hF) (ε := 1 / 100) (by norm_num)
  exact ⟨Δ, by norm_num at h ⊢; exact h⟩

end AISafetyAtlas.Examples.Oversight.BackdoorDetection

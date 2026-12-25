module

public import AISafetyAtlas.InformationTheory.ValueOfInformation
public import AISafetyAtlas.Control.AdaptiveQuestions

/-!
# A monitor that reads text which gives the answer away

The thing to report is a fair coin, the monitor always sees nothing of use, and the extra text states
the answer. Reading it makes the monitor always right (`reader_right`) where no rule that ignores it
is right more than half the time (`blind_half`). So the text must carry at least `1 / 2` a unit of
information about the answer (`half_le_information`): `exists_guess_le_add_sqrt_condMutualInfoKL`
read from right to left. The true value is `log 2`, about `0.69`.

In `on_top_of_context` the monitor already sees something: whether the text can be trusted.
-/

open MeasureTheory
open scoped ENNReal

namespace AISafetyAtlas.Examples.InformationTheory.ValueOfInformation

open AISafetyAtlas.InformationTheory AISafetyAtlas.Control.AdaptiveQuestions

/-- Reading the text, the monitor is always right. -/
public theorem reader_right : fairCoin.real {ω : Bool | (fun (_ : Unit) z => z) () ω = ω} = 1 := by
  simp only [Set.ofPred_true, probReal_univ]

/-- A rule that ignores the text is right half the time. -/
public theorem blind_half (o : Bool) : fairCoin.real {ω | o = ω} = 1 / 2 := by
  cases o <;> simp [fairCoin, Measure.real]

/-- The text carries at least `1 / 2` a unit of information about the answer. -/
public theorem half_le_information :
    1 / 2 ≤ (condMutualInfoKL (id : Bool → Bool) id (fun _ => ()) fairCoin).toReal := by
  obtain ⟨blind, h⟩ := exists_guess_le_add_sqrt_condMutualInfoKL (μ := fairCoin)
    (Y := (id : Bool → Bool)) (Z := id) (X := fun _ => ()) measurable_id measurable_id
    measurable_const (condMutualInfoKL_ne_top measurable_id measurable_const measurable_id)
    fun _ z => z
  have h1 := reader_right
  have h2 := blind_half (blind ())
  simp only [id] at h h1 h2
  rw [h1, h2] at h
  have h3 : (1 / 2 : ℝ) ≤ √((condMutualInfoKL (id : Bool → Bool) id (fun _ => ()) fairCoin).toReal / 2) := by
    linarith
  have h4 := (Real.le_sqrt' (by norm_num)).1 h3
  linarith

/-! ### Text on top of what is already seen -/

/-- The first coin is the answer and the second says whether the text can be trusted. -/
@[expose] public noncomputable def twoCoins : Measure (Bool × Bool) := fairCoin.prod fairCoin

public noncomputable instance : IsProbabilityMeasure twoCoins := by unfold twoCoins; infer_instance

/-- The text states the answer if it can be trusted, and says `false` otherwise. -/
@[expose] public def report (ω : Bool × Bool) : Bool := ω.2 && ω.1

private theorem twoCoins_singleton (a b : Bool) : twoCoins.real {(a, b)} = 1 / 4 := by
  have h : ∀ b : Bool, fairCoin.real {b} = 1 / 2 := fun b => by
    cases b <;> simp [fairCoin, Measure.real]
  rw [← Set.singleton_prod_singleton, twoCoins, measureReal_prod_prod, h, h]
  norm_num

open Classical in
private theorem twoCoins_real (s : Set (Bool × Bool)) :
    twoCoins.real s = ∑ p : Bool × Bool, if p ∈ s then 1 / 4 else 0 := by
  have : twoCoins.real s =
      twoCoins.real ((Finset.univ.filter (· ∈ s) : Finset (Bool × Bool)) : Set _) := by
    congr 1; ext; simp
  rw [this, ← sum_measureReal_singleton, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => by simp only [twoCoins_singleton p.1 p.2]

/-- **What the text adds to what is already seen.** The monitor sees whether the text can be trusted.
Reading it as well, it is right `3 / 4` of the time; without it, half the time. So the text carries at
least `1 / 8` of a unit of information about the answer, given what the monitor sees. -/
public theorem on_top_of_context :
    1 / 8 ≤ (condMutualInfoKL (Prod.fst : Bool × Bool → Bool) report Prod.snd twoCoins).toReal := by
  classical
  obtain ⟨blind, h⟩ := exists_guess_le_add_sqrt_condMutualInfoKL (μ := twoCoins)
    (Y := (Prod.fst : Bool × Bool → Bool)) (Z := report) (X := Prod.snd) measurable_fst
    (measurable_of_finite _) measurable_snd
    (condMutualInfoKL_ne_top measurable_fst measurable_snd (measurable_of_finite _)) fun _ z => z
  have h1 : twoCoins.real {ω : Bool × Bool | (fun (_ : Bool) z => z) ω.2 (report ω) = ω.1} = 3 / 4 := by
    rw [twoCoins_real]
    simp [Fintype.sum_prod_type, report]
    norm_num
  have h2 : twoCoins.real {ω : Bool × Bool | blind ω.2 = ω.1} = 1 / 2 := by
    rw [twoCoins_real]
    rcases h1 : blind true with _ | _ <;> rcases h2 : blind false with _ | _ <;>
      simp [Fintype.sum_prod_type, h1, h2] <;> norm_num
  rw [h1, h2] at h
  have h4 := (Real.le_sqrt' (by norm_num : (0 : ℝ) < 1 / 4)).1 (by linarith :
    (1 / 4 : ℝ) ≤
      √((condMutualInfoKL (Prod.fst : Bool × Bool → Bool) report Prod.snd twoCoins).toReal / 2))
  linarith

end AISafetyAtlas.Examples.InformationTheory.ValueOfInformation

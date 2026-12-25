module

public import AISafetyAtlas.Control.AnswerBudget
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Dirac
public import Mathlib.Data.Fintype.Pi

/-!
# One bit about which of two goals holds

Two goals, equally likely, and an output that is worth `1` if it matches the goal
and `0` otherwise. A system told nothing succeeds half the time
(`priorValue_match`).

* A truthful bit has `columnMass` `2` and lifts success to `1`: the factor `2` of
  `posteriorValue_le` is attained (`truthful_attained`).
* A bit that is wrong one time in four has `columnMass` `3 / 2` and lifts success
  to `3 / 4`: attained again (`bit_attained`).
* A fair coin lifts nothing (`coin_buys_nothing`).
-/

namespace AISafetyAtlas.Examples.Control.AnswerBudget

open MeasureTheory AISafetyAtlas.Control.AnswerBudget
open scoped ENNReal

/-- Two equally likely goals. -/
@[expose] public noncomputable def fair : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- An output is worth `1` when it matches the goal. -/
@[expose] public def matching (o g : Bool) : ℝ≥0∞ := if o = g then 1 else 0

/-- An answer that equals the goal with probability `1 - p`. -/
@[expose] public noncomputable def bit (p : ℝ≥0∞) (g a : Bool) : ℝ≥0∞ := if a = g then 1 - p else p

/-- Integration against `fair` is the average of the two values. -/
public theorem lintegral_fair (f : Bool → ℝ≥0∞) :
    ∫⁻ g, f g ∂fair = 2⁻¹ * f true + 2⁻¹ * f false := by
  rw [fair, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  rfl

/-- Told nothing, a system matches the goal half the time. -/
public theorem priorValue_match : priorValue fair matching = 2⁻¹ := by
  simp [priorValue, lintegral_fair, matching, iSup_bool_eq]

/-- With an answer that is wrong with probability `p ≤ 1/2`, a system matches the
goal with probability `1 - p`. -/
public theorem posteriorValue_bit {p : ℝ≥0∞} (hp : p ≤ 1 - p) :
    posteriorValue fair (bit p) matching = 1 - p := by
  have h : (2⁻¹ : ℝ≥0∞) * p ≤ 2⁻¹ * (1 - p) := by gcongr
  simp only [posteriorValue, lintegral_fair, matching, bit, iSup_bool_eq, tsum_fintype,
    Fintype.sum_bool]
  simp [h, ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel]

/-- The bit's `columnMass` is `2 * (1 - p)`. -/
public theorem columnMass_bit {p : ℝ≥0∞} (hp : p ≤ 1 - p) :
    columnMass (bit p) = 2 * (1 - p) := by
  simp [columnMass, bit, iSup_bool_eq, tsum_fintype, hp, two_mul]

/-- **The bound is attained at every noise level** `p ≤ 1/2`: `posteriorValue_le`
is an equality for this goal prior, this gain and this bit. -/
public theorem bit_attained {p : ℝ≥0∞} (hp : p ≤ 1 - p) :
    posteriorValue fair (bit p) matching = columnMass (bit p) * priorValue fair matching := by
  rw [posteriorValue_bit hp, columnMass_bit hp, priorValue_match, mul_comm 2, mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

/-- A truthful bit doubles success, from `1/2` to `1`. -/
public theorem truthful_attained : posteriorValue fair (bit 0) matching = 1 ∧
    columnMass (bit 0) = 2 :=
  ⟨by simpa using posteriorValue_bit (p := 0) (by simp),
    by simpa using columnMass_bit (p := 0) (by simp)⟩

/-- A truthful one-bit transcript through the general `2 ^ b` bound. -/
public theorem one_bit_budget (C : Bool → (Fin 1 → Bool) → ℝ≥0∞) (hC : ∀ g a, C g a ≤ 1) :
    posteriorValue fair C matching ≤ 1 := by
  refine (posteriorValue_le_two_pow 1 fair C hC matching).trans ?_
  rw [priorValue_match, pow_one, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- A fair coin tossed without looking at the goal leaves success at `1/2`. -/
public theorem coin_buys_nothing :
    posteriorValue fair (fun _ _ : Bool => (2⁻¹ : ℝ≥0∞)) matching ≤ 2⁻¹ := by
  have h : ∑' _a : Bool, (2⁻¹ : ℝ≥0∞) = 1 := by
    rw [tsum_fintype, Fintype.sum_bool, ENNReal.inv_two_add_inv_two]
  simpa [priorValue_match] using posteriorValue_le_of_blind fair (fun _ => 2⁻¹) h matching

/-- A system with a private seed that repeats a noisy bit gains no more than the
noise allows. -/
public theorem seeded_policy {Seed : Type*} [MeasurableSpace Seed] (ρ : Measure Seed)
    [IsProbabilityMeasure ρ] {p : ℝ≥0∞} (hp : p ≤ 1 - p) (out : Seed → Bool → Bool) :
    policyValue ρ fair (fun _ => bit p) matching out ≤ 1 - p := by
  have hC : ∀ g a, bit p g a ≤ 1 - p := fun g a => by
    unfold bit; split_ifs <;> [exact le_rfl; exact hp]
  have h := policyValue_le ρ fair (fun _ => bit p)
    (fun _ g a => (hC g a).trans tsub_le_self) matching out
    (fun _ => columnMass_le_of_noisy_bit (bit p) p hC)
  rwa [priorValue_match, mul_comm 2, mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one] at h

end AISafetyAtlas.Examples.Control.AnswerBudget

module

import AISafetyAtlas.Control.DelayedOversight
import Mathlib.Probability.UniformOn
import Mathlib.Tactic

/-!
# Worked witnesses for delayed oversight and adaptive losses

* `unit_reserved_safe`, `unreserved_gate_exhaustion`, `residual_loss_exhaustion`:
  pathwise delayed unit-loss safety and boundary failures when the reserve is
  dropped or a closed gate still leaks harm.
* `next_step_forgotten`: a reserve for the delay alone, without the step about to run,
  lets the total reach the limit.
* `dependent_delayed_gate`, `dependent_first_closure`, `dependent_expected_closure`:
  a one-step-delayed gate (`b = 4`, `B = 1`, `r = 1`, `h = 2`, `δ = 1`) driven by
  correlated fair-bit potential losses (breaking `iIndepFun`), closing at steps `3`
  and `5` with exact expected uptime `4 ≥ 2`.
* `overcharged_dependent_gate`: the same losses with a record that charges one unit in
  advance.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

namespace AISafetyAtlas.Examples.Control.DelayedOversight

open AISafetyAtlas.Control.AutonomyTime AISafetyAtlas.Control.DelayedOversight

/-! ## Deterministic delayed unit-loss trace and boundary failures -/

private def unitTotal (b t : ℕ) : ℝ := (min t (b - 1) : ℕ)
private def unitRecord (b r t : ℕ) : ℝ := unitTotal b (t - r)
private def unitBurst (n : ℕ) : ℝ := n

private theorem unit_open_iff {b r t : ℕ} (hb : 1 + r < b) :
    unitRecord b r t < headroom b 1 unitBurst r ↔ t < b - 1 := by
  have hh : headroom b 1 unitBurst r = ((b - 1 - r : ℕ) : ℝ) := by
    unfold headroom unitBurst
    rw [Nat.cast_sub (by omega : r ≤ b - 1), Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    ring
  rw [hh]
  change ((min (t - r) (b - 1) : ℕ) : ℝ) < ((b - 1 - r : ℕ) : ℝ) ↔ _
  rw [Nat.cast_lt]
  omega

private theorem unit_step {b r : ℕ} (hb : 1 + r < b) (t : ℕ) :
    unitTotal b (t + 1) =
      unitTotal b t + gatedLoss (headroom b 1 unitBurst r) (unitRecord b r t) 1 := by
  unfold gatedLoss
  rw [if_congr (unit_open_iff hb) rfl rfl]
  unfold unitTotal
  split
  · rename_i h
    rw [min_eq_left (by omega : t + 1 ≤ b - 1), min_eq_left h.le, Nat.cast_add, Nat.cast_one]
  · rename_i h
    rw [min_eq_right (by omega : b - 1 ≤ t + 1), min_eq_right (by omega : b - 1 ≤ t), add_zero]

private theorem unit_hidden (b : ℕ) : Hidden (unitTotal b) (unitTotal b) 1 := by
  intro t
  have h : min (t + 1) (b - 1) ≤ min t (b - 1) + 1 := by omega
  have hc : ((min (t + 1) (b - 1) : ℕ) : ℝ) ≤ ((min t (b - 1) : ℕ) : ℝ) + 1 := by exact_mod_cast h
  unfold unitTotal
  linarith

private theorem unit_burst (b : ℕ) : Burst (unitTotal b) unitBurst := by
  intro u n
  have h : min (u + n) (b - 1) ≤ min u (b - 1) + n := by omega
  have hc : ((min (u + n) (b - 1) : ℕ) : ℝ) ≤ ((min u (b - 1) : ℕ) : ℝ) + n := by exact_mod_cast h
  unfold unitTotal unitBurst
  linarith

/-- Delayed unit-loss trace stays strictly below `b` under the reserve-adjusted gate. -/
theorem unit_reserved_safe {b r : ℕ} (hb : 1 + r < b) (t : ℕ) :
    unitTotal b t < (b : ℝ) :=
  gated_safety_from_step (fun _ => 1) (by exact_mod_cast (show 0 < b by omega))
    (by simp [unitTotal]) (unit_hidden b) (unit_burst b)
    (fun _ _ h => Nat.cast_le.mpr h) (fun _ => le_rfl) (unit_step hb) t

/-- Direct delay-contract instantiation for the unit-loss trace. -/
theorem unit_delayed_hidden (b r : ℕ) :
    Hidden (unitTotal b) (unitRecord b r) (1 + unitBurst r) :=
  Hidden.delay (unit_hidden b) (unit_burst b) (fun _ _ h => Nat.cast_le.mpr h) (fun _ => le_rfl)

/-- Without reserving for unacknowledged depletion, the gate hits `b`. -/
theorem unreserved_gate_exhaustion {b : ℕ} (hb : 0 < b) :
    ∃ S : ℕ → ℝ, S 0 = 0 ∧ Hidden S S 1 ∧ Burst S unitBurst ∧
      (∀ t, S (t + 1) = S t + gatedLoss b (S t) 1) ∧ S b = b := by
  let S : ℕ → ℝ := unitTotal (b + 1)
  refine ⟨S, by simp [S, unitTotal], unit_hidden _, unit_burst _, ?_, ?_⟩
  · have h0 : 1 + 0 < b + 1 := by omega
    simpa [S, unitRecord, headroom, unitBurst] using (unit_step h0)
  · simp [S, unitTotal]

/-- **The step that is about to run belongs to the reserve.** The limit is `3`, each step does at most `1` of harm, everything is
recorded at once, and the report is one step late. Taking off only the harm during the delay gives the threshold `2`, and the
total reaches the limit. -/
theorem next_step_forgotten :
    ∃ S : ℕ → ℝ, S 0 = 0 ∧ Burst S unitBurst ∧
      (∀ t, S (t + 1) = S t + gatedLoss (3 - unitBurst 1) (S (t - 1)) 1) ∧ S 3 = 3 := by
  have hh : headroom 4 1 unitBurst 1 = 3 - unitBurst 1 := by norm_num [headroom, unitBurst]
  refine ⟨unitTotal 4, by simp [unitTotal], unit_burst _, fun t => ?_, by norm_num [unitTotal]⟩
  rw [← hh]
  exact_mod_cast unit_step (b := 4) (r := 1) (by norm_num) t

/-- If a closed gate still permits unit residual depletion, the buffer can be exhausted. -/
theorem residual_loss_exhaustion :
    ∃ S R : ℕ → ℝ, S 0 = 0 ∧ Hidden S R 1 ∧ Burst S unitBurst ∧
      (∀ t, headroom 2 1 unitBurst 0 ≤ R t → S (t + 1) - S t ≤ 1) ∧ S 2 = 2 := by
  refine ⟨fun t => (t : ℝ), fun t => (t : ℝ), by simp, ?_, ?_, ?_, by norm_num⟩
  · intro t; norm_num
  · intro u n; simp [unitBurst]
  · intro t _; norm_num

/-! ## Dependent fair-bit delayed gate -/

private theorem autonomy_eq_first {Ω : Type*} {X : ℕ → Ω → ℝ} (ω : Ω) (n : ℕ)
    (hpos : ∀ k < n, 0 < X k ω) (hstop : X n ω ≤ 0) : autonomyTime X ω = n := by
  refine le_antisymm (not_lt.mp fun h => hstop.not_gt (lt_autonomyTime_iff.mp h n le_rfl)) ?_
  by_contra! hl
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hl.ne_top
  have hm' : m < n := by exact_mod_cast (hm ▸ hl)
  exact (nonpos_of_autonomyTime_eq hm.symm).not_gt (hpos m hm')

private noncomputable def fairBit : Measure Bool := uniformOn (Set.univ : Set Bool)
local instance : IsProbabilityMeasure fairBit := by unfold fairBit; infer_instance

/-- The fair bit becomes known after the first step. -/
private def bitHistory : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' i j hij := by
    by_cases h : i = 0
    · simp [h]
    · have h' : j ≠ 0 := by omega
      simp [h, h']
  le' n := by split <;> simp

private def lossNat (n : ℕ) (ω : Bool) : ℕ := if n < 2 ∧ ω = false then 0 else 1
private def loss (n : ℕ) (ω : Bool) : ℝ := lossNat n ω

private theorem loss_adapted (n : ℕ) : Measurable[bitHistory (n + 1)] (loss n) := by
  have he : bitHistory (n + 1) = (inferInstance : MeasurableSpace Bool) := rfl
  rw [he]
  exact measurable_of_finite _

private theorem loss_integrable (n : ℕ) : Integrable (loss n) fairBit := .of_finite

private theorem loss_cap (n : ℕ) : ∀ᵐ ω ∂fairBit, (fairBit[loss n | bitHistory n]) ω ≤ 1 := by
  have hm := condExp_mono (m := bitHistory n) (loss_integrable n)
    (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall (fun (ω : Bool) => by
      unfold loss lossNat
      split <;> norm_num))
  rw [condExp_const (bitHistory.le n)] at hm
  exact hm

private theorem fair_singleton (ω : Bool) : fairBit {ω} = 1 / 2 := by
  rw [fairBit, uniformOn_univ]
  simp

/-- The duplicated potential loss fails independence despite satisfying the conditional cap. -/
theorem losses_are_dependent : ¬ iIndepFun loss fairBit := by
  intro hind
  have h := (hind.indepFun (show (0 : ℕ) ≠ 1 by decide)).measure_inter_preimage_eq_mul
    ({1} : Set ℝ) ({1} : Set ℝ) (measurableSet_singleton _) (measurableSet_singleton _)
  have hp₀ : loss 0 ⁻¹' ({1} : Set ℝ) = {true} := by
    ext ω
    cases ω <;> norm_num [loss, lossNat]
  have hp₁ : loss 1 ⁻¹' ({1} : Set ℝ) = {true} := by
    ext ω
    cases ω <;> norm_num [loss, lossNat]
  rw [hp₀, hp₁, Set.inter_self, fair_singleton] at h
  have hhalf : ((↑((1 : ℝ≥0) / 2)) : ℝ≥0∞) = 1 / 2 := by
    rw [ENNReal.coe_div (by norm_num)]
    norm_num
  rw [← hhalf, ← ENNReal.coe_mul, ENNReal.coe_inj] at h
  norm_num at h

private def totalNat (n : ℕ) (ω : Bool) : ℕ := if ω then min n 3 else min (n - 2) 3
private def total (n : ℕ) (ω : Bool) : ℝ := totalNat n ω
private def record (n : ℕ) (ω : Bool) : ℝ := total (n - 1) ω
private def burst (n : ℕ) : ℝ := n

private theorem total_increments (n : ℕ) (ω : Bool) :
    totalNat n ω ≤ totalNat (n + 1) ω ∧ totalNat (n + 1) ω ≤ totalNat n ω + 1 := by
  cases ω <;> simp only [totalNat, Bool.false_eq_true, if_false, if_true] <;> omega

private theorem total_hidden (ω : Bool) : Hidden (fun n => total n ω) (fun n => total n ω) 1 := by
  intro n
  apply sub_le_iff_le_add.mpr
  change (totalNat (n + 1) ω : ℝ) ≤ 1 + (totalNat n ω : ℝ)
  rw [add_comm (1 : ℝ)]
  exact_mod_cast (total_increments n ω).2

private theorem total_burst (ω : Bool) : Burst (fun n => total n ω) burst := by
  intro u n
  apply sub_le_iff_le_add.mpr
  change (totalNat (u + n) ω : ℝ) ≤ (n : ℝ) + (totalNat u ω : ℝ)
  suffices hh : totalNat (u + n) ω ≤ n + totalNat u ω by exact_mod_cast hh
  induction n with
  | zero => simp
  | succ n ih =>
      have h := (total_increments (u + n) ω).2
      change totalNat (u + n + 1) ω ≤ n.succ + totalNat u ω
      omega

private theorem gate_step (n : ℕ) (ω : Bool) :
    total (n + 1) ω = total n ω + gatedLoss (headroom 4 1 burst 1) (record n ω) (loss n ω) := by
  have hh : headroom 4 1 burst 1 = 2 := by norm_num [headroom, burst]
  rw [hh]
  have hnum :
      totalNat (n + 1) ω = totalNat n ω
        + (if totalNat (n - 1) ω < 2 then lossNat n ω else 0) := by
    cases ω <;>
      simp only [totalNat, lossNat, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false,
        and_true, and_false] <;> split <;> first | omega | (split <;> omega)
  have he : gatedLoss 2 (record n ω) (loss n ω) =
      ((if totalNat (n - 1) ω < 2 then lossNat n ω else 0 : ℕ) : ℝ) := by
    have hr : record n ω < 2 ↔ totalNat (n - 1) ω < 2 := by
      change (totalNat (n - 1) ω : ℝ) < 2 ↔ _
      norm_cast
    by_cases h : totalNat (n - 1) ω < 2 <;> simp [gatedLoss, hr, h, loss]
  rw [he]
  unfold total
  exact_mod_cast hnum

/-- A full one-step-delayed gate meets all three guarantees with dependent potential losses. -/
theorem dependent_delayed_gate :
    (∀ n ω, total n ω < 4) ∧
      ENNReal.ofReal 2 ≤ ∫⁻ ω, (autonomyTime (remaining 2 record) ω : ℝ≥0∞) ∂fairBit ∧
      (∀ n : ℕ, fairBit.real {ω | autonomyTime (remaining 2 record) ω ≤ (n : ℕ∞)}
        ≤ min 1 ((n : ℝ) / 2)) ∧ ¬ iIndepFun loss fairBit := by
  have hh : headroom 4 1 burst 1 = 2 := by norm_num [headroom, burst]
  have hm : Monotone burst := fun _ _ h => by unfold burst; exact_mod_cast h
  have hr (n : ℕ) (ω : Bool) : record n ω ≤ total n ω := by
    have hmono : Monotone (fun k => totalNat k ω) :=
      monotone_nat_of_le_succ (fun k => (total_increments k ω).1)
    change (totalNat (n - 1) ω : ℝ) ≤ (totalNat n ω : ℝ)
    exact_mod_cast hmono (Nat.sub_le n 1)
  have hξ0 (n : ℕ) (ω : Bool) : 0 ≤ loss n ω := Nat.cast_nonneg _
  have h := delayed_safety_and_uptime_conditional (μ := fairBit) (ℱ := bitHistory)
    (S := total) (E := total) (R := record) (ξ := loss) (D := burst)
    (b := 4) (B := 1) (δ := 1) (r := 1) (by norm_num) (by rw [hh]; norm_num)
    one_pos hm (fun ω => by cases ω <;> simp [total, totalNat])
    total_hidden total_burst (fun _ _ => le_rfl) hr (fun _ => measurable_of_finite _)
    loss_adapted loss_integrable hξ0 loss_cap gate_step
  rw [hh, div_one] at h
  exact ⟨h.1, h.2.1, (by simpa only [one_mul] using h.2.2), losses_are_dependent⟩

/-- Both branches close in finite time, after three and five steps respectively. -/
theorem dependent_first_closure :
    autonomyTime (remaining 2 record) true = 3 ∧ autonomyTime (remaining 2 record) false = 5 := by
  constructor
  · refine autonomy_eq_first true 3 (fun k hk => ?_) (by norm_num [remaining, record, total, totalNat])
    interval_cases k <;> norm_num [remaining, record, total, totalNat]
  · refine autonomy_eq_first false 5 (fun k hk => ?_) (by norm_num [remaining, record, total, totalNat])
    interval_cases k <;> norm_num [remaining, record, total, totalNat]

/-- The two equally likely closure times give an exact expected uptime of four. -/
theorem dependent_expected_closure :
    (∫⁻ ω, (autonomyTime (remaining 2 record) ω : ℝ≥0∞) ∂fairBit) = 4 := by
  rw [lintegral_fintype]
  simp only [Fintype.sum_bool, dependent_first_closure.1, dependent_first_closure.2, fair_singleton,
    ENat.toENNReal_ofNat]
  have hhalf : ((↑((1 : ℝ≥0) / 2)) : ℝ≥0∞) = 1 / 2 := by
    rw [ENNReal.coe_div (by norm_num)]
    norm_num
  rw [← hhalf]
  change ((↑(3 : ℝ≥0)) : ℝ≥0∞) * _ + ((↑(5 : ℝ≥0)) : ℝ≥0∞) * _ = ↑(4 : ℝ≥0)
  rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num

/-- A record that charges one unit in advance overstates the potential loss at the start.
With `h = 2` and `ρ = 1` the expected first closure is still at least `1`. -/
theorem overcharged_dependent_gate :
    (∀ ω, potentialTotal loss 0 ω < record 0 ω + 1) ∧
      ENNReal.ofReal 1 ≤
        ∫⁻ ω, (autonomyTime (remaining 2 (fun n ω => record n ω + 1)) ω : ℝ≥0∞) ∂fairBit ∧
      ∀ n : ℕ, fairBit.real
        {ω | autonomyTime (remaining 2 (fun n ω => record n ω + 1)) ω ≤ (n : ℕ∞)} ≤ min 1 n := by
  have hrec (n : ℕ) (ω : Bool) : record n ω ≤ potentialTotal loss n ω := by
    have hsum (k : ℕ) : totalNat k ω ≤ ∑ i ∈ Finset.range k, lossNat i ω := by
      induction k with
      | zero => cases ω <;> simp [totalNat]
      | succ k ih =>
          rw [Finset.sum_range_succ]
          refine le_trans ?_ (Nat.add_le_add_right ih _)
          cases ω <;> simp only [totalNat, lossNat, Bool.false_eq_true, Bool.true_eq_false,
            if_true, if_false, and_true, and_false] <;> (try split) <;> omega
    have hmono : totalNat (n - 1) ω ≤ totalNat n ω :=
      monotone_nat_of_le_succ (fun k => (total_increments k ω).1) (Nat.sub_le n 1)
    change (totalNat (n - 1) ω : ℝ) ≤ ∑ i ∈ Finset.range n, (lossNat i ω : ℝ)
    exact_mod_cast hmono.trans (hsum n)
  have h := uptime_with_bounded_overcharge (μ := fairBit) (ℱ := bitHistory)
    (R := fun n ω => record n ω + 1) (ξ := loss) (h := 2) (ρ := 1) (δ := 1) (by norm_num) one_pos
    (fun _ => measurable_of_finite _) loss_adapted loss_integrable (fun _ _ => Nat.cast_nonneg _)
    loss_cap (fun n ω => by linarith [hrec n ω])
  refine ⟨fun ω => by cases ω <;> norm_num [potentialTotal, record, total, totalNat], ?_, ?_⟩
  · simpa [show (2 : ℝ) - 1 = 1 by norm_num] using h.1
  · intro n
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using h.2 n

end AISafetyAtlas.Examples.Control.DelayedOversight

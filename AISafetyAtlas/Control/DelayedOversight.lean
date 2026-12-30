module

public import AISafetyAtlas.Control.AutonomyTime
import Mathlib.Tactic

/-!
# Stopping in time when reports of harm come late

Harm adds up, and the total must stay below `b`. The system is stopped when the reported harm reaches a threshold, and the report is
`r` steps late. Stopping at `b` itself is then too late.

* `Hidden.delay` -- at most `B` of the harm is not yet recorded, **counting the step that is about to run**, and at most `D r` can happen
  in `r` steps. So a report that is `r` steps late hides at most `B + D r`. Even if everything is recorded at once, `B` is at least
  the largest harm of one step. Without it the limit can be reached: `AISafetyAtlas.Examples.Control.DelayedOversight`.
* `gated_safety_from_step` -- stop at `b - (B + D r)`, and the total stays strictly below `b` at every step.
* `uptime_from_conditional_potential` -- the running time that is left: if the mean harm of a step is at most `δ`, whatever happened
  before, and the report never exceeds the harm, the expected time to the first stop is at least the threshold divided by `δ`.
* `delayed_safety_and_uptime_conditional` -- both together, with a bound on the chance of an early stop.
* `uptime_with_bounded_overcharge` -- reports that may exceed the harm by up to `ρ`, for example when a case is counted before it is
  confirmed. The two bounds on the first stop then hold with the threshold lowered by `ρ`.

## Scope

Harm is a number that adds up, and nothing more is added while the system is stopped: a stopped system that still does harm is not
covered. The report is compared with the threshold at every step, so if it falls again, the system goes on. `B`, `D` and `δ` are inputs.
The bounds on the running time are about the first stop, ask for harm that is never negative, and are lower bounds only. The combined
theorem needs a report that never exceeds the harm done. The losses may depend on each other.

## Provenance

Atlas statements. The bound on the running time is `AISafetyAtlas.Control.AutonomyTime`, which names its sources. The reserve is
elementary. No novelty is claimed.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace AISafetyAtlas.Control.DelayedOversight

open AISafetyAtlas.Control.AutonomyTime

/-- At most `B` of cumulative depletion `S` is started and not yet acknowledged in `E`: the total at the end of step `t`
against the record at its start. So `B` covers the step that is about to run. -/
@[expose] public def Hidden (S E : ℕ → ℝ) (B : ℝ) : Prop := ∀ t, S (t + 1) - E t ≤ B

/-- At most `D n` of depletion `S` can accumulate over any window of `n` steps. -/
@[expose] public def Burst (S : ℕ → ℝ) (D : ℕ → ℝ) : Prop := ∀ u n, S (u + n) - S u ≤ D n

/-- Delaying acknowledgment by `r` steps hides at most the unacknowledged bound `B` plus
the `r`-step burst `D r`. -/
public theorem Hidden.delay {S E R : ℕ → ℝ} {B : ℝ} {D : ℕ → ℝ} {r : ℕ}
    (h : Hidden S E B) (hD : Burst S D) (mono : Monotone D)
    (hR : ∀ t, E (t - r) ≤ R t) : Hidden S R (B + D r) := fun t => by
  have h1 := h (t - r)
  have h2 := hD (t - r + 1) (t - (t - r))
  rw [show t - r + 1 + (t - (t - r)) = t + 1 by omega] at h2
  linarith [hR t, mono (by omega : t - (t - r) ≤ r)]

private theorem total_lt {S R K K' : ℕ → ℝ} {H B : ℝ}
    (hS : S 0 = 0) (hK : Monotone K') (h0 : 0 < H + K' 0 + B)
    (hshut : ∀ t, H ≤ R t - K t → S (t + 1) ≤ S t)
    (hhid : ∀ t, R t - K t < H → S (t + 1) - R t + K t ≤ K' t + B) (T : ℕ) :
    S (T + 1) < H + K' T + B := by
  induction T with
  | zero =>
    rcases le_or_gt H (R 0 - K 0) with h | h <;> [linarith [hshut 0 h]; linarith [hhid 0 h]]
  | succ T ih =>
    rcases le_or_gt H (R (T + 1) - K (T + 1)) with h | h
    · linarith [hshut _ h, hK (Nat.le_succ T)]
    · linarith [hhid _ h]

/-- Effective headroom after reserving for hidden depletion `B` and `r`-step burst `D r`. -/
@[expose] public def headroom (b B : ℝ) (D : ℕ → ℝ) (r : ℕ) : ℝ := b - (B + D r)

/-- Executed loss in one step: `potential` while the report is strictly below `h`, else `0`. -/
@[expose] public noncomputable def gatedLoss (h report potential : ℝ) : ℝ :=
  if report < h then potential else 0

private theorem gated_safety {S E R : ℕ → ℝ} {D : ℕ → ℝ} {b B : ℝ} {r : ℕ}
    (hb : 0 < b) (hS : S 0 = 0) (hH : Hidden S E B) (hD : Burst S D)
    (hm : Monotone D) (hR : ∀ t, E (t - r) ≤ R t)
    (hclosed : ∀ t, headroom b B D r ≤ R t → S (t + 1) ≤ S t) (t : ℕ) : S t < b := by
  cases t with
  | zero => rw [hS]; exact hb
  | succ t =>
    have hdelay := hH.delay hD hm hR
    have h := total_lt (R := R) (H := headroom b B D r) (B := B + D r)
      (K := fun _ => 0) (K' := fun _ => 0) hS monotone_const
      (by dsimp [headroom]; linarith)
      (fun j hj => hclosed j (by simpa using hj))
      (fun j _ => by simpa using hdelay j) t
    dsimp [headroom] at h
    linarith

/-- **Pathwise safety under delayed reports.** If executed depletion stops whenever the
delayed report reaches `headroom b B D r`, cumulative depletion stays strictly below `b`. -/
public theorem gated_safety_from_step {S E R : ℕ → ℝ} {D : ℕ → ℝ} {b B : ℝ} {r : ℕ}
    (ξ : ℕ → ℝ) (hb : 0 < b) (hS : S 0 = 0) (hH : Hidden S E B) (hD : Burst S D)
    (hm : Monotone D) (hR : ∀ t, E (t - r) ≤ R t)
    (hstep : ∀ t, S (t + 1) = S t + gatedLoss (headroom b B D r) (R t) (ξ t))
    (t : ℕ) : S t < b := by
  refine gated_safety hb hS hH hD hm hR (fun j hj => ?_) t
  rw [hstep, gatedLoss, if_neg (not_lt.mpr hj), add_zero]

section AdaptiveUptime

variable {Ω : Type*}

/-- Remaining effective headroom before the delayed report closes the gate. -/
@[expose] public def remaining (h : ℝ) (R : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := h - R n ω

/-- Cumulative potential loss over the first `n` steps. -/
@[expose] public def potentialTotal (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, ξ k ω

private theorem gated_below_potential {S R ξ : ℕ → Ω → ℝ} {h : ℝ}
    (hS : ∀ ω, S 0 ω = 0) (hξ : ∀ k ω, 0 ≤ ξ k ω)
    (hstep : ∀ k ω, S (k + 1) ω = S k ω + gatedLoss h (R k ω) (ξ k ω))
    (n : ℕ) (ω : Ω) : S n ω ≤ potentialTotal ξ n ω := by
  induction n with
  | zero => simp [hS, potentialTotal]
  | succ n ih =>
    rw [hstep, potentialTotal, sum_range_succ]
    refine add_le_add ih ?_
    unfold gatedLoss
    split
    · exact le_rfl
    · exact hξ n ω

private theorem survival_mono {X Y : ℕ → Ω → ℝ} (h : ∀ n ω, X n ω ≤ Y n ω) (n : ℕ) :
    {ω | (n : ℕ∞) < autonomyTime X ω} ⊆ {ω | (n : ℕ∞) < autonomyTime Y ω} := by
  intro ω hω
  exact lt_autonomyTime_iff.mpr fun k hk =>
    (lt_autonomyTime_iff.mp hω k hk).trans_le (h k ω)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem shutdown_risk_from_potential {R ξ : ℕ → Ω → ℝ} {h δ : ℝ} (hh : 0 < h)
    (hi : ∀ n, Integrable (ξ n) μ) (hξ0 : ∀ n ω, 0 ≤ ξ n ω)
    (hmean : ∀ n, ∫ ω, ξ n ω ∂μ ≤ δ) (hdom : ∀ n ω, R n ω ≤ potentialTotal ξ n ω)
    (n : ℕ) :
    μ.real {ω | autonomyTime (remaining h R) ω ≤ (n : ℕ∞)} ≤ min 1 (δ * n / h) := by
  have hsub : {ω | autonomyTime (remaining h R) ω ≤ (n : ℕ∞)} ⊆
      {ω | h ≤ potentialTotal ξ n ω} := by
    intro ω hω
    change h ≤ potentialTotal ξ n ω
    by_contra! hu
    refine (not_lt_of_ge hω) (lt_autonomyTime_iff.mpr fun k hk => ?_)
    have hsum : potentialTotal ξ k ω ≤ potentialTotal ξ n ω :=
      sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun i _ _ => hξ0 i ω)
    exact sub_pos.mpr ((hdom k ω).trans_lt (hsum.trans_lt hu))
  have hU0 : 0 ≤ᵐ[μ] potentialTotal ξ n :=
    Filter.Eventually.of_forall fun ω => sum_nonneg fun k _ => hξ0 k ω
  have hUi : Integrable (potentialTotal ξ n) μ :=
    integrable_finsetSum _ (fun k _ => hi k)
  have hm := mul_meas_ge_le_integral_of_nonneg hU0 hUi h
  have hsum : (∫ ω, potentialTotal ξ n ω ∂μ) ≤ δ * n := by
    unfold potentialTotal
    rw [integral_finsetSum _ (fun k _ => hi k)]
    calc
      _ ≤ ∑ _k ∈ range n, δ := sum_le_sum fun k _ => hmean k
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  refine le_min measureReal_le_one ((measureReal_mono hsub).trans ?_)
  exact (le_div_iff₀ hh).mpr (by linarith)

variable {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}

private theorem mean_le_from_conditional {ξ : ℕ → Ω → ℝ} {δ : ℝ}
    (hmean : ∀ n, ∀ᵐ ω ∂μ, (μ[ξ n | ℱ n]) ω ≤ δ) (n : ℕ) :
    ∫ ω, ξ n ω ∂μ ≤ δ := by
  calc
    _ = ∫ ω, (μ[ξ n | ℱ n]) ω ∂μ := (integral_condExp (ℱ.le n)).symm
    _ ≤ ∫ _ω : Ω, δ ∂μ :=
      integral_mono_ae integrable_condExp (integrable_const δ) (hmean n)
    _ = δ := by simp

/-- **Expected time to first closure under conditional drift.** Each nonnegative potential
loss `ξ n` is revealed by `ℱ (n + 1)` with `E[ξ n | ℱ n] ≤ δ`. Any measurable report
dominated by `potentialTotal ξ` yields expected first closure at least `h / δ`. -/
public theorem uptime_from_conditional_potential {R ξ : ℕ → Ω → ℝ} {h δ : ℝ} (hδ : 0 < δ)
    (hR : ∀ n, Measurable (R n)) (hξ : ∀ n, Measurable[ℱ (n + 1)] (ξ n))
    (hi : ∀ n, Integrable (ξ n) μ) (hξ0 : ∀ n ω, 0 ≤ ξ n ω)
    (hmean : ∀ n, ∀ᵐ ω ∂μ, (μ[ξ n | ℱ n]) ω ≤ δ)
    (hdom : ∀ n ω, R n ω ≤ potentialTotal ξ n ω) :
    ENNReal.ofReal (h / δ) ≤ ∫⁻ ω, (autonomyTime (remaining h R) ω : ℝ≥0∞) ∂μ := by
  have hadapt (n : ℕ) : Measurable[ℱ n] (drain h ξ n) :=
    measurable_const.sub (Finset.measurable_sum _ fun k hk =>
      (hξ k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) le_rfl)
  have hint (n : ℕ) : Integrable (drain h ξ n) μ :=
    (integrable_const h).sub (integrable_finsetSum _ fun k _ => hi k)
  have hdiff (n : ℕ) : (fun ω => drain h ξ n ω - drain h ξ (n + 1) ω) = ξ n := by
    funext ω
    simp [drain, Finset.sum_range_succ]
  have habs (n : ℕ) : (fun ω => |drain h ξ n ω - drain h ξ (n + 1) ω|) = ξ n := by
    funext ω
    rw [show drain h ξ n ω - drain h ξ (n + 1) ω = ξ n ω from congrFun (hdiff n) ω,
      abs_of_nonneg (hξ0 n ω)]
  have hdrain := setIntegral_div_le_setLIntegral_autonomyTime
    (μ := μ) (ℱ := ℱ) (X := drain h ξ) hadapt hint (c := δ) hδ
    (fun n => by rw [hdiff]; filter_upwards [hmean n] with ω hω _ using hω)
    (fun n => by rw [habs]; filter_upwards [hmean n] with ω hω _ using hω)
    (A := Set.univ) MeasurableSet.univ
  have hh : ENNReal.ofReal (h / δ) ≤
      ∫⁻ ω, (autonomyTime (drain h ξ) ω : ℝ≥0∞) ∂μ := by
    simpa [drain, Finset.sum_range_zero] using hdrain
  have hrecord n : Measurable (remaining h R n) := measurable_const.sub (hR n)
  refine hh.trans ?_
  rw [lintegral_autonomyTime (fun n => (hadapt n).mono (ℱ.le n) le_rfl),
    lintegral_autonomyTime hrecord]
  exact ENNReal.tsum_le_tsum fun n => measure_mono
    (survival_mono (fun k ω => sub_le_sub_left (hdom k ω) h) n)

/-- **First closure when reports overcharge.** If the report exceeds the potential loss by at
most `ρ < h`, the expected first closure is at least `(h - ρ) / δ`, and closure by step `n` has
probability at most `min 1 (δ * n / (h - ρ))`. The losses may depend on the past. -/
public theorem uptime_with_bounded_overcharge {R ξ : ℕ → Ω → ℝ} {h ρ δ : ℝ} (hh : ρ < h)
    (hδ : 0 < δ) (hR : ∀ n, Measurable (R n)) (hξ : ∀ n, Measurable[ℱ (n + 1)] (ξ n))
    (hi : ∀ n, Integrable (ξ n) μ) (hξ0 : ∀ n ω, 0 ≤ ξ n ω)
    (hmean : ∀ n, ∀ᵐ ω ∂μ, (μ[ξ n | ℱ n]) ω ≤ δ)
    (hcharge : ∀ n ω, R n ω ≤ potentialTotal ξ n ω + ρ) :
    ENNReal.ofReal ((h - ρ) / δ) ≤ ∫⁻ ω, (autonomyTime (remaining h R) ω : ℝ≥0∞) ∂μ ∧
      ∀ n : ℕ, μ.real {ω | autonomyTime (remaining h R) ω ≤ (n : ℕ∞)} ≤
        min 1 (δ * n / (h - ρ)) := by
  have hdom n ω : R n ω - ρ ≤ potentialTotal ξ n ω := sub_le_iff_le_add.mpr (hcharge n ω)
  have he : remaining h R = remaining (h - ρ) (fun n ω => R n ω - ρ) := by
    funext n ω
    unfold remaining
    ring
  rw [he]
  exact ⟨uptime_from_conditional_potential hδ (fun n => (hR n).sub_const ρ) hξ hi hξ0 hmean hdom,
    shutdown_risk_from_potential (sub_pos.mpr hh) hi hξ0 (mean_le_from_conditional hmean) hdom⟩

/-- **Combined delayed safety and adaptive first-closure guarantees.** Under a reserve-adjusted
delayed gate with nonnegative adapted potential losses capped conditionally by `δ`, the true
buffer is never exhausted (`S n ω < b`), expected first closure is at least `headroom / δ`,
and early closure by step `n` has probability at most `min 1 (δ * n / headroom)`. -/
public theorem delayed_safety_and_uptime_conditional {S E R ξ : ℕ → Ω → ℝ} {D : ℕ → ℝ}
    {b B δ : ℝ} {r : ℕ}
    (hb : 0 < b) (hh : 0 < headroom b B D r) (hδ : 0 < δ) (hm : Monotone D)
    (hS : ∀ ω, S 0 ω = 0) (hH : ∀ ω, Hidden (fun n => S n ω) (fun n => E n ω) B)
    (hD : ∀ ω, Burst (fun n => S n ω) D) (hR : ∀ n ω, E (n - r) ω ≤ R n ω)
    (hRlow : ∀ n ω, R n ω ≤ S n ω) (hRm : ∀ n, Measurable (R n))
    (hξ : ∀ n, Measurable[ℱ (n + 1)] (ξ n)) (hi : ∀ n, Integrable (ξ n) μ)
    (hξ0 : ∀ n ω, 0 ≤ ξ n ω)
    (hmean : ∀ n, ∀ᵐ ω ∂μ, (μ[ξ n | ℱ n]) ω ≤ δ)
    (hstep : ∀ n ω, S (n + 1) ω = S n ω + gatedLoss (headroom b B D r) (R n ω) (ξ n ω)) :
    (∀ n ω, S n ω < b) ∧
      ENNReal.ofReal (headroom b B D r / δ) ≤
        ∫⁻ ω, (autonomyTime (remaining (headroom b B D r) R) ω : ℝ≥0∞) ∂μ ∧
      ∀ n : ℕ, μ.real {ω | autonomyTime (remaining (headroom b B D r) R) ω ≤ (n : ℕ∞)} ≤
        min 1 (δ * n / headroom b B D r) := by
  have hdom n ω := (hRlow n ω).trans (gated_below_potential hS hξ0 hstep n ω)
  exact ⟨fun n ω => gated_safety_from_step (fun n => ξ n ω) hb (hS ω) (hH ω) (hD ω) hm
      (fun n => hR n ω) (fun n => hstep n ω) n,
    uptime_from_conditional_potential hδ hRm hξ hi hξ0 hmean hdom,
    shutdown_risk_from_potential hh hi hξ0 (mean_le_from_conditional hmean) hdom⟩

end AdaptiveUptime

end AISafetyAtlas.Control.DelayedOversight

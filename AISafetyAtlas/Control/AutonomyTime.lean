module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# How long a system can run before its buffer is used up

`X n` is the buffer after `n` steps: how far the system is from the level at which a person has to
step in. `autonomyTime X` is the first step at which the buffer is used up. The buffer may rise and
fall at random; `δ` bounds its average loss per step over the runs that are still going.

* `integral_div_le_lintegral_autonomyTime`: if the average loss is at most `δ` and the average size
  of a step is bounded, the expected time is at least `E[X 0] / δ`.
* `lintegral_autonomyTime_le`: if the average loss is at least `δ` and a run never ends more than `c`
  below zero, the expected time is at most `(E[X 0] + c) / δ`. The bound `c` is the most a single
  step can overshoot by.
* `measureReal_autonomyTime_le`: a run that starts at `b`, never rises above `b` and loses at most
  `δ` per step on average has ended by step `n` with probability at most `δ * n / b`.
* `setIntegral_div_le_setLIntegral_autonomyTime` and `setLIntegral_autonomyTime_le`: the first two
  with the loss averaged given what is known at each step, over any event known at the start, such as
  a given starting buffer.
* `div_le_lintegral_autonomyTime_drain` and `lintegral_autonomyTime_drain_le`: the first two for
  independent losses.

## Scope

The bound on the average loss is the same in every step and there is one threshold. An expected time
is no promise about a single run: a system that fails with probability `p` in every step has expected
time `1 / p` and fails in its first step with probability `p`. `measureReal_autonomyTime_le` is the
statement about early failure.

`AISafetyAtlas.Examples.Control.AutonomyTime` shows that all three bounds are attained and that the
lower bound fails without a bound on the size of a step.

## Provenance

C. Azevedo, *Minimal Oversight*, arXiv:2606.15563v1, Proposition 3, gives the expected autonomy time
`B / μ` for a buffer `B` that moves as a Brownian motion with drift `-μ`. This module treats steps
instead of continuous time. For independent Gaussian losses with mean `μ` the formula is then a lower
bound, because a run can end below zero.

The first two bounds are the additive drift theorems of T. Kötzing and M. S. Krejca, *First-Hitting
Times Under Additive Drift*, PPSN 2018, Theorems 7 and 5, read in arXiv:1805.09415v1. They are proved
here from averages over the surviving runs, without martingales.
`docs/provenance/autonomy-time.md` compares the statements.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace AISafetyAtlas.Control.AutonomyTime

variable {Ω : Type*}

/-- The first step at which the buffer `X` is used up, that is `X n ≤ 0`; `⊤` if that never
happens. -/
@[expose] public noncomputable def autonomyTime (X : ℕ → Ω → ℝ) (ω : Ω) : ℕ∞ :=
  hittingAfter X (Iic 0) 0 ω

/-- The run is still going after step `n` exactly when the buffer has been positive so far. -/
public theorem lt_autonomyTime_iff {X : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} :
    (n : ℕ∞) < autonomyTime X ω ↔ ∀ k ≤ n, 0 < X k ω := by
  constructor
  · intro h k hk
    have := notMem_of_lt_hittingAfter (u := X) (s := Iic 0) (n := 0) (ω := ω) (k := k)
      (lt_of_le_of_lt (Nat.cast_le.2 hk : (k : ℕ∞) ≤ n) h) (Nat.zero_le _)
    simpa using this
  · intro h
    by_contra! hle
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle)
    have hmem := hittingAfter_mem_set_of_ne_top (u := X) (s := Iic 0) (n := 0) (ω := ω)
      (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle)
    have hX : X m ω ≤ 0 := by
      have e : (hittingAfter X (Iic 0) 0 ω) = ((m : ℕ) : WithTop ℕ) := hm.symm
      rw [e] at hmem
      exact hmem
    exact absurd (h m (by exact_mod_cast hm ▸ hle)) (not_lt.2 hX)

/-- When the run ends, the buffer is used up. -/
public theorem nonpos_of_autonomyTime_eq {X : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (h : autonomyTime X ω = n) : X n ω ≤ 0 := by
  by_contra! hX
  refine (lt_irrefl (n : ℕ∞)) ?_
  have : (n : ℕ∞) < autonomyTime X ω := lt_autonomyTime_iff.2 fun k hk => by
    rcases hk.lt_or_eq with hk | rfl
    · exact lt_autonomyTime_iff.1 (h ▸ (by exact_mod_cast hk)) k le_rfl
    · exact hX
  rwa [h] at this

/-- The buffer at step `n`, or at the end of the run if that came earlier, written as the initial
buffer minus the losses so far. -/
private noncomputable def stopped (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  X 0 ω - ∑ k ∈ Finset.range n, {ω | (k : ℕ∞) < autonomyTime X ω}.indicator
    (fun ω => X k ω - X (k + 1) ω) ω

private theorem stopped_eq {X : ℕ → Ω → ℝ} {ω : Ω} : ∀ {n : ℕ}, (n : ℕ∞) ≤ autonomyTime X ω →
    stopped X n ω = X n ω
  | 0, _ => by simp [stopped]
  | n + 1, h => by
    have hn : (n : ℕ∞) < autonomyTime X ω := lt_of_lt_of_le (by exact_mod_cast n.lt_succ_self) h
    have ih := stopped_eq hn.le
    rw [stopped, Finset.sum_range_succ, ← sub_sub, ← stopped, ih, indicator_of_mem (by exact hn)]
    ring

private theorem stopped_eq_end {X : ℕ → Ω → ℝ} {ω : Ω} {m : ℕ} (h : autonomyTime X ω = m) :
    ∀ {n : ℕ}, m ≤ n → stopped X n ω = X m ω := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact stopped_eq h.ge
  | succ n hn ih =>
    rw [stopped, Finset.sum_range_succ, ← sub_sub, ← stopped, ih, indicator_of_notMem, sub_zero]
    simpa [h] using hn

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- Whether the run is still going is an event. -/
public theorem measurableSet_lt_autonomyTime {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    MeasurableSet {ω | (n : ℕ∞) < autonomyTime X ω} := by
  have : {ω | (n : ℕ∞) < autonomyTime X ω} = ⋂ k ≤ n, {ω | 0 < X k ω} := by
    ext ω; simp [lt_autonomyTime_iff]
  rw [this]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (hX k)

/-- The expected length of the run is the sum of the probabilities that it is still going. -/
public theorem lintegral_autonomyTime {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) :
    ∫⁻ ω, (autonomyTime X ω : ℝ≥0∞) ∂μ = ∑' n : ℕ, μ {ω | (n : ℕ∞) < autonomyTime X ω} := by
  have h : ∀ t : ℕ∞, (t : ℝ≥0∞) = ∑' n : ℕ, if (n : ℕ∞) < t then 1 else 0 := by
    intro t
    induction t using ENat.recTopCoe with
    | top => simp
    | coe m =>
      rw [tsum_eq_sum (s := Finset.range m) fun n hn => by simpa using hn]
      rw [Finset.sum_congr rfl fun n hn => if_pos (by simpa using hn)]
      simp
  calc ∫⁻ ω, (autonomyTime X ω : ℝ≥0∞) ∂μ
      = ∫⁻ ω, ∑' n : ℕ, {ω | (n : ℕ∞) < autonomyTime X ω}.indicator 1 ω ∂μ :=
        lintegral_congr fun ω => by rw [h]; simp [indicator_apply]
    _ = ∑' n : ℕ, μ {ω | (n : ℕ∞) < autonomyTime X ω} := by
        rw [lintegral_tsum fun n =>
          (measurable_one.indicator (measurableSet_lt_autonomyTime hX n)).aemeasurable]
        exact tsum_congr fun n => lintegral_indicator_one (measurableSet_lt_autonomyTime hX n)

private theorem integral_stopped {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hi : ∀ n, Integrable (X n) μ) (n : ℕ) :
    Integrable (stopped X n) μ ∧ ∫ ω, stopped X n ω ∂μ = ∫ ω, X 0 ω ∂μ -
      ∑ k ∈ Finset.range n, ∫ ω in {ω | (k : ℕ∞) < autonomyTime X ω}, (X k ω - X (k + 1) ω) ∂μ := by
  have hk : ∀ k : ℕ, Integrable ({ω | (k : ℕ∞) < autonomyTime X ω}.indicator
      fun ω => X k ω - X (k + 1) ω) μ := fun k =>
    ((hi k).sub (hi (k + 1))).indicator (measurableSet_lt_autonomyTime hX k)
  refine ⟨(hi 0).sub (integrable_finsetSum _ fun k _ => hk k), ?_⟩
  unfold stopped
  rw [integral_sub (hi 0) (integrable_finsetSum _ fun k _ => hk k),
    integral_finsetSum _ fun k _ => hk k]
  congr 1
  exact Finset.sum_congr rfl fun k _ => integral_indicator (measurableSet_lt_autonomyTime hX k)

section Finite

variable [IsFiniteMeasure μ]

/-- **Lower bound.** If the runs still going lose at most `δ` per step on average, and their average
step has bounded size, then the expected time is at least the expected initial buffer over `δ`. -/
public theorem integral_div_le_lintegral_autonomyTime {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hi : ∀ n, Integrable (X n) μ) {δ c : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ n : ℕ, ∫ ω in {ω | (n : ℕ∞) < autonomyTime X ω}, (X n ω - X (n + 1) ω) ∂μ
      ≤ δ * μ.real {ω | (n : ℕ∞) < autonomyTime X ω})
    (hstep : ∀ n : ℕ, ∫ ω in {ω | (n : ℕ∞) < autonomyTime X ω}, |X n ω - X (n + 1) ω| ∂μ
      ≤ c * μ.real {ω | (n : ℕ∞) < autonomyTime X ω}) :
    ENNReal.ofReal ((∫ ω, X 0 ω ∂μ) / δ) ≤ ∫⁻ ω, (autonomyTime X ω : ℝ≥0∞) ∂μ := by
  rw [lintegral_autonomyTime hX]
  by_cases hfin : ∑' n : ℕ, μ {ω | (n : ℕ∞) < autonomyTime X ω} = ∞
  · rw [hfin]; exact le_top
  let A : ℕ → Set Ω := fun n => {ω | (n : ℕ∞) < autonomyTime X ω}
  have hA : ∀ n, MeasurableSet (A n) := measurableSet_lt_autonomyTime hX
  let W : Ω → ℝ≥0∞ := fun ω => ‖X 0 ω‖ₑ + ∑' k, (A k).indicator (fun ω => ‖X k ω - X (k + 1) ω‖ₑ) ω
  have hstep' : ∀ k, ∫⁻ ω in A k, ‖X k ω - X (k + 1) ω‖ₑ ∂μ ≤ ENNReal.ofReal c * μ (A k) := by
    intro k
    have h1 := ((hi k).sub (hi (k + 1))).integrableOn (s := A k)
    have h2 := ofReal_integral_norm_eq_lintegral_enorm h1
    simp only [Pi.sub_apply] at h2
    rw [← h2]
    refine (ENNReal.ofReal_le_ofReal (hstep k)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal]
  have hW : ∫⁻ ω, W ω ∂μ ≠ ∞ := by
    have hm : ∀ k, Measurable ((A k).indicator fun ω => ‖X k ω - X (k + 1) ω‖ₑ) := fun k =>
      (((hX k).sub (hX (k + 1))).enorm).indicator (hA k)
    rw [lintegral_add_left (hX 0).enorm, lintegral_tsum fun k => (hm k).aemeasurable]
    refine ENNReal.add_ne_top.2 ⟨(hi 0).2.ne, ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k =>
      (lintegral_indicator (hA k) _).le.trans (hstep' k))⟩
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hp : Tendsto (fun n => μ (A n)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin
  have htail : Tendsto (fun n => (∫⁻ ω in A n, W ω ∂μ).toReal) atTop (𝓝 0) := by
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_setLIntegral_zero hW hp)
  have hsum : Summable fun n => μ.real (A n) := ENNReal.summable_toReal hfin
  have hbound : ∀ n, ∫ ω, X 0 ω ∂μ - δ * ∑' k, μ.real (A k) ≤ (∫⁻ ω in A n, W ω ∂μ).toReal := by
    intro n
    obtain ⟨hs, he⟩ := integral_stopped hX hi n
    have h1 : ∫ ω, X 0 ω ∂μ - δ * ∑' k, μ.real (A k) ≤ ∫ ω, stopped X n ω ∂μ := by
      rw [he]
      have h2 : ∑ k ∈ Finset.range n, ∫ ω in A k, (X k ω - X (k + 1) ω) ∂μ
          ≤ δ * ∑ k ∈ Finset.range n, μ.real (A k) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hdrift k
      have h3 : ∑ k ∈ Finset.range n, μ.real (A k) ≤ ∑' k, μ.real (A k) :=
        hsum.sum_le_tsum _ fun _ _ => measureReal_nonneg
      have := mul_le_mul_of_nonneg_left h3 hδ.le
      linarith
    have h4 : ∫ ω, stopped X n ω ∂μ ≤ ∫ ω in A n, stopped X n ω ∂μ := by
      rw [← integral_indicator (hA n)]
      refine integral_mono hs (hs.indicator (hA n)) fun ω => ?_
      by_cases hω : ω ∈ A n
      · rw [indicator_of_mem hω]
      · rw [indicator_of_notMem hω]
        have hle : autonomyTime X ω ≤ n := not_lt.1 hω
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle)
        rw [stopped_eq_end hm.symm (by exact_mod_cast hm ▸ hle)]
        exact nonpos_of_autonomyTime_eq hm.symm
    have h5 : ∀ ω, ‖stopped X n ω‖ₑ ≤ W ω := fun ω => by
      refine (enorm_sub_le).trans (add_le_add le_rfl ((enorm_sum_le _ _).trans ?_))
      refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (Finset.range n))
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hω : ω ∈ A k
      · rw [indicator_of_mem hω]; rw [indicator_of_mem (by exact hω)]
      · rw [indicator_of_notMem hω]; rw [indicator_of_notMem (by exact hω)]; simp
    refine h1.trans (h4.trans ((le_abs_self _).trans ?_))
    rw [← Real.norm_eq_abs, ← toReal_enorm]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top hW (setLIntegral_le_lintegral _ _))
      ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono h5))
  have hfinal : ∫ ω, X 0 ω ∂μ - δ * ∑' k, μ.real (A k) ≤ 0 := ge_of_tendsto' htail hbound
  rw [← ENNReal.ofReal_toReal hfin, ENNReal.tsum_toReal_eq fun n => measure_ne_top _ _]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hδ).2 ?_)
  have : δ * ∑' k, μ.real (A k) = (∑' k : ℕ, (μ (A k)).toReal) * δ := mul_comm _ _
  linarith

/-- **Upper bound.** If the runs still going lose at least `δ` per step on average, and no run ends
more than `c` below zero, then the expected time is at most `(E[X 0] + c) / δ`. -/
public theorem lintegral_autonomyTime_le {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hi : ∀ n, Integrable (X n) μ) {δ c : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ n : ℕ, δ * μ.real {ω | (n : ℕ∞) < autonomyTime X ω}
      ≤ ∫ ω in {ω | (n : ℕ∞) < autonomyTime X ω}, (X n ω - X (n + 1) ω) ∂μ)
    (hover : ∀ᵐ ω ∂μ, ∀ n : ℕ, (n : ℕ∞) ≤ autonomyTime X ω → -c ≤ X n ω) :
    ∫⁻ ω, (autonomyTime X ω : ℝ≥0∞) ∂μ
      ≤ ENNReal.ofReal ((∫ ω, X 0 ω ∂μ + c * μ.real univ) / δ) := by
  rw [lintegral_autonomyTime hX, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  obtain ⟨hs, he⟩ := integral_stopped hX hi n
  have h1 : -c * μ.real univ ≤ ∫ ω, stopped X n ω ∂μ := by
    have : ∫ _ω, -c ∂μ = -c * μ.real univ := by simp [mul_comm]
    rw [← this]
    refine integral_mono_ae (integrable_const _) hs ?_
    filter_upwards [hover] with ω hω
    rcases le_or_gt (n : ℕ∞) (autonomyTime X ω) with h | h
    · rw [stopped_eq h]; exact hω n h
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h.ne_top
      rw [stopped_eq_end hm.symm (by exact_mod_cast (hm ▸ h).le)]
      exact hω m hm.le
  have h2 : δ * ∑ k ∈ Finset.range n, μ.real {ω | (k : ℕ∞) < autonomyTime X ω}
      ≤ ∑ k ∈ Finset.range n, ∫ ω in {ω | (k : ℕ∞) < autonomyTime X ω},
        (X k ω - X (k + 1) ω) ∂μ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hdrift k
  have h3 : ∑ k ∈ Finset.range n, μ {ω | (k : ℕ∞) < autonomyTime X ω}
      = ENNReal.ofReal (∑ k ∈ Finset.range n, μ.real {ω | (k : ℕ∞) < autonomyTime X ω}) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
    exact Finset.sum_congr rfl fun _ _ => (ofReal_measureReal).symm
  rw [h3]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hδ).2 ?_)
  linarith

omit [IsFiniteMeasure μ] in
/-- **The risk of an early end.** A run that starts at `b`, never rises above `b` and loses at most
`δ` per step on average has ended by step `n` with probability at most `δ * n / b`. -/
public theorem measureReal_autonomyTime_le [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hi : ∀ n, Integrable (X n) μ) {δ b : ℝ} (hδ : 0 ≤ δ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = b)
    (hdrift : ∀ n : ℕ, ∫ ω in {ω | (n : ℕ∞) < autonomyTime X ω}, (X n ω - X (n + 1) ω) ∂μ
      ≤ δ * μ.real {ω | (n : ℕ∞) < autonomyTime X ω})
    (hmax : ∀ᵐ ω ∂μ, ∀ n : ℕ, (n : ℕ∞) ≤ autonomyTime X ω → X n ω ≤ b) (n : ℕ) :
    b * μ.real {ω | autonomyTime X ω ≤ n} ≤ δ * n := by
  obtain ⟨hs, he⟩ := integral_stopped hX hi n
  have hE : {ω | autonomyTime X ω ≤ n} = {ω | (n : ℕ∞) < autonomyTime X ω}ᶜ := by
    ext ω; simp
  have hmE : MeasurableSet {ω | autonomyTime X ω ≤ n} :=
    hE ▸ (measurableSet_lt_autonomyTime hX n).compl
  have h1 : b * μ.real {ω | autonomyTime X ω ≤ n} ≤ ∫ ω, (b - stopped X n ω) ∂μ := by
    rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const b hmE]
    refine integral_mono_ae ((integrable_const b).indicator hmE) ((integrable_const b).sub hs) ?_
    filter_upwards [hmax] with ω hω
    by_cases h : autonomyTime X ω ≤ n
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)
      rw [indicator_of_mem (by exact h), stopped_eq_end hm.symm (by exact_mod_cast hm ▸ h)]
      linarith [nonpos_of_autonomyTime_eq hm.symm]
    · rw [indicator_of_notMem (by exact h), stopped_eq (not_le.1 h).le]
      linarith [hω n (not_le.1 h).le]
  have hb : ∫ ω, X 0 ω ∂μ = b := by rw [integral_congr_ae h0]; simp
  rw [integral_sub (integrable_const b) hs, he, hb] at h1
  have h2 : ∑ k ∈ Finset.range n, ∫ ω in {ω | (k : ℕ∞) < autonomyTime X ω},
      (X k ω - X (k + 1) ω) ∂μ ≤ ∑ _k ∈ Finset.range n, δ :=
    Finset.sum_le_sum fun k _ => (hdrift k).trans (mul_le_of_le_one_right hδ measureReal_le_one)
  simp only [integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h1 h2
  linarith

section History

variable {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {X : ℕ → Ω → ℝ}

omit [IsFiniteMeasure μ] in
/-- Whether the run is still going after step `n` is known at step `n`. -/
private theorem measurableSet_lt_of_adapted (hX : ∀ n, Measurable[ℱ n] (X n)) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | (n : ℕ∞) < autonomyTime X ω} := by
  have : {ω | (n : ℕ∞) < autonomyTime X ω} = ⋂ k : ℕ, ⋂ _ : k ≤ n, {ω | 0 < X k ω} := by
    ext ω; simp [lt_autonomyTime_iff]
  rw [this]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
    ((hX k).mono (ℱ.mono hk) le_rfl) measurableSet_Ioi

/-- An upper bound on a conditional expectation while the run is going bounds the integral over the
runs still going. -/
private theorem setIntegral_le_of_condExp (hX : ∀ n, Measurable[ℱ n] (X n))
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) {f : Ω → ℝ} (hf : Integrable f μ) {n : ℕ} {r : ℝ}
    (h : ∀ᵐ ω ∂μ, (n : ℕ∞) < autonomyTime X ω → (μ[f | ℱ n]) ω ≤ r) :
    ∫ ω in {ω | (n : ℕ∞) < autonomyTime X ω}, f ω ∂(μ.restrict A)
      ≤ r * (μ.restrict A).real {ω | (n : ℕ∞) < autonomyTime X ω} := by
  have hS := measurableSet_lt_of_adapted hX n
  have hS' := ℱ.le n _ hS
  have hSA : MeasurableSet[ℱ n] ({ω | (n : ℕ∞) < autonomyTime X ω} ∩ A) :=
    hS.inter (ℱ.mono (Nat.zero_le n) _ hA)
  rw [Measure.restrict_restrict hS', measureReal_restrict_apply hS',
    ← setIntegral_condExp (ℱ.le n) hf hSA]
  calc ∫ ω in {ω | (n : ℕ∞) < autonomyTime X ω} ∩ A, (μ[f | ℱ n]) ω ∂μ
      ≤ ∫ _ω in {ω | (n : ℕ∞) < autonomyTime X ω} ∩ A, r ∂μ := by
        refine setIntegral_mono_on_ae integrable_condExp.integrableOn
          (integrable_const r).integrableOn (ℱ.le n _ hSA) ?_
        filter_upwards [h] with ω hω hmem using hω hmem.1
    _ = r * μ.real ({ω | (n : ℕ∞) < autonomyTime X ω} ∩ A) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **Lower bound, given the history.** `ℱ n` is what is known at step `n`, and `A` is any event known
at the start, for example that the initial buffer has a given value. -/
public theorem setIntegral_div_le_setLIntegral_autonomyTime (hX : ∀ n, Measurable[ℱ n] (X n))
    (hi : ∀ n, Integrable (X n) μ) {δ c : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ n : ℕ, ∀ᵐ ω ∂μ, (n : ℕ∞) < autonomyTime X ω →
      (μ[fun ω => X n ω - X (n + 1) ω | ℱ n]) ω ≤ δ)
    (hstep : ∀ n : ℕ, ∀ᵐ ω ∂μ, (n : ℕ∞) < autonomyTime X ω →
      (μ[fun ω => |X n ω - X (n + 1) ω| | ℱ n]) ω ≤ c)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    ENNReal.ofReal ((∫ ω in A, X 0 ω ∂μ) / δ) ≤ ∫⁻ ω in A, (autonomyTime X ω : ℝ≥0∞) ∂μ :=
  integral_div_le_lintegral_autonomyTime (fun n => (hX n).mono (ℱ.le n) le_rfl)
    (fun n => (hi n).restrict) hδ
    (fun n => setIntegral_le_of_condExp hX hA ((hi n).sub (hi (n + 1))) (hdrift n))
    (fun n => setIntegral_le_of_condExp hX hA ((hi n).sub (hi (n + 1))).abs (hstep n))

/-- **Upper bound, given the history.** `ℱ n` is what is known at step `n`, and `A` is any event known
at the start. -/
public theorem setLIntegral_autonomyTime_le (hX : ∀ n, Measurable[ℱ n] (X n))
    (hi : ∀ n, Integrable (X n) μ) {δ c : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ n : ℕ, ∀ᵐ ω ∂μ, (n : ℕ∞) < autonomyTime X ω →
      δ ≤ (μ[fun ω => X n ω - X (n + 1) ω | ℱ n]) ω)
    (hover : ∀ᵐ ω ∂μ, ∀ n : ℕ, (n : ℕ∞) ≤ autonomyTime X ω → -c ≤ X n ω)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    ∫⁻ ω in A, (autonomyTime X ω : ℝ≥0∞) ∂μ
      ≤ ENNReal.ofReal ((∫ ω in A, X 0 ω ∂μ + c * μ.real A) / δ) := by
  have h := lintegral_autonomyTime_le (μ := μ.restrict A) (δ := δ) (c := c)
    (fun n => (hX n).mono (ℱ.le n) le_rfl) (fun n => (hi n).restrict) hδ (fun n => ?_)
    (ae_restrict_of_ae hover)
  · simpa [measureReal_restrict_apply] using h
  have hneg : ∀ᵐ ω ∂μ, (n : ℕ∞) < autonomyTime X ω →
      (μ[fun ω => -(X n ω - X (n + 1) ω) | ℱ n]) ω ≤ -δ := by
    filter_upwards [hdrift n, condExp_neg (μ := μ) (fun ω => X n ω - X (n + 1) ω) (ℱ n)]
      with ω h1 h2 h3
    have h2' : (μ[fun ω => -(X n ω - X (n + 1) ω) | ℱ n]) ω
        = -(μ[fun ω => X n ω - X (n + 1) ω | ℱ n]) ω := h2
    rw [h2']
    exact neg_le_neg (h1 h3)
  have := setIntegral_le_of_condExp hX hA ((hi n).sub (hi (n + 1))).neg hneg
  have e : ∫ ω in {ω | (n : ℕ∞) < autonomyTime X ω}, (-(X n - X (n + 1))) ω ∂(μ.restrict A)
      = -∫ ω in {ω | (n : ℕ∞) < autonomyTime X ω}, (X n ω - X (n + 1) ω) ∂(μ.restrict A) :=
    integral_neg _
  rw [e] at this
  linarith

end History

end Finite

section Walk

variable [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}

/-- A buffer that starts at `b` and loses `ξ n` in step `n`. -/
@[expose] public def drain (b : ℝ) (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  b - ∑ k ∈ Finset.range n, ξ k ω

omit [MeasurableSpace Ω] in
private theorem drain_sub (b : ℝ) (n : ℕ) (ω : Ω) :
    drain b ξ n ω - drain b ξ (n + 1) ω = ξ n ω := by
  simp [drain, Finset.sum_range_succ]

omit [IsProbabilityMeasure μ] in
/-- The loss in step `n` does not depend on whether the run is still going. -/
private theorem setIntegral_drain (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ μ) {b : ℝ}
    {g : ℝ → ℝ} (hg : Measurable g) (n : ℕ) :
    ∫ ω in {ω | (n : ℕ∞) < autonomyTime (drain b ξ) ω}, g (ξ n ω) ∂μ
      = (∫ ω, g (ξ n ω) ∂μ) * μ.real {ω | (n : ℕ∞) < autonomyTime (drain b ξ) ω} := by
  have hD : ∀ n, Measurable (drain b ξ n) := fun n =>
    measurable_const.sub (Finset.measurable_sum _ fun k _ => hξ k)
  have hS := measurableSet_lt_autonomyTime hD n
  let past : Ω → (Finset.range n → ℝ) := fun ω k => ξ k ω
  have hpast : IndepFun past (ξ n) μ := by
    have := hind.indepFun_finset (Finset.range n) {n} (by simp) hξ
    exact this.comp measurable_id (measurable_pi_apply (⟨n, by simp⟩ : ({n} : Finset ℕ)))
  let T : Set (Finset.range n → ℝ) :=
    ⋂ k : ℕ, ⋂ hk : k ≤ n, {x | 0 < b - ∑ j : Finset.range k,
      x ⟨j, Finset.range_mono hk j.2⟩}
  have hT : MeasurableSet T := MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
    measurableSet_lt measurable_const
      (measurable_const.sub (Finset.measurable_sum _ fun j _ => measurable_pi_apply _))
  have hST : {ω | (n : ℕ∞) < autonomyTime (drain b ξ) ω} = past ⁻¹' T := by
    ext ω
    simp only [mem_ofPred_eq, lt_autonomyTime_iff, T, mem_preimage, mem_iInter, drain, past]
    refine forall₂_congr fun k hk => ?_
    rw [Finset.sum_coe_sort (Finset.range k) fun j => ξ j ω]
  have hi := IndepFun.integral_fun_mul_eq_mul_integral
    (hpast.comp (φ := T.indicator fun _ => (1 : ℝ)) (ψ := g) (measurable_const.indicator hT) hg)
    (((measurable_const.indicator hT).comp (measurable_pi_lambda _ fun k => hξ k)).aestronglyMeasurable)
    ((hg.comp (hξ n)).aestronglyMeasurable)
  rw [← integral_indicator hS, mul_comm, ← integral_indicator_one hS]
  convert hi using 1
  · refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [Function.comp, hST]
    by_cases h : past ω ∈ T
    · rw [indicator_of_mem (by exact h), indicator_of_mem h, one_mul]
    · rw [indicator_of_notMem (by exact h), indicator_of_notMem h, zero_mul]
  · congr 1
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [Function.comp, hST]
    by_cases h : past ω ∈ T
    · rw [indicator_of_mem (by exact h), indicator_of_mem h]; rfl
    · rw [indicator_of_notMem (by exact h), indicator_of_notMem h]

/-- **Independent losses, lower bound.** With mean at most `δ` in every step, a buffer `b` lasts at
least `b / δ` steps on average. -/
public theorem div_le_lintegral_autonomyTime_drain (hξ : ∀ n, Measurable (ξ n))
    (hi : ∀ n, Integrable (ξ n) μ) (hind : iIndepFun ξ μ) {b δ c : ℝ} (hδ : 0 < δ)
    (hmean : ∀ n, ∫ ω, ξ n ω ∂μ ≤ δ) (hstep : ∀ n, ∫ ω, |ξ n ω| ∂μ ≤ c) :
    ENNReal.ofReal (b / δ) ≤ ∫⁻ ω, (autonomyTime (drain b ξ) ω : ℝ≥0∞) ∂μ := by
  have h := integral_div_le_lintegral_autonomyTime (μ := μ) (X := drain b ξ) (δ := δ) (c := c)
    (fun n => measurable_const.sub (Finset.measurable_sum _ fun k _ => hξ k))
    (fun n => (integrable_const b).sub (integrable_finsetSum _ fun k _ => hi k)) hδ
    (fun n => ?_) (fun n => ?_)
  · simpa [drain] using h
  · simp only [drain_sub]
    rw [show ∫ ω in {ω | (n : ℕ∞) < autonomyTime (drain b ξ) ω}, ξ n ω ∂μ = _ from
      setIntegral_drain hξ hind (g := id) measurable_id n]
    exact mul_le_mul_of_nonneg_right (hmean n) measureReal_nonneg
  · simp only [drain_sub]
    rw [setIntegral_drain hξ hind (g := fun x => |x|) (by fun_prop) n]
    exact mul_le_mul_of_nonneg_right (hstep n) measureReal_nonneg

/-- **Independent losses, upper bound.** With mean at least `δ` and no loss above `c`, a buffer `b`
lasts at most `(b + c) / δ` steps on average. -/
public theorem lintegral_autonomyTime_drain_le (hξ : ∀ n, Measurable (ξ n))
    (hi : ∀ n, Integrable (ξ n) μ) (hind : iIndepFun ξ μ) {b δ c : ℝ} (hδ : 0 < δ)
    (hmean : ∀ n, δ ≤ ∫ ω, ξ n ω ∂μ) (hstep : ∀ᵐ ω ∂μ, ∀ n, ξ n ω ≤ c) :
    ∫⁻ ω, (autonomyTime (drain b ξ) ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal ((b + c) / δ) := by
  have hc : 0 ≤ c := by
    have h1 : ∫ ω, ξ 0 ω ∂μ ≤ ∫ _ω, c ∂μ := integral_mono_ae (hi 0) (integrable_const c)
      (hstep.mono fun ω h => h 0)
    rw [integral_const, probReal_univ, one_smul] at h1
    linarith [hmean 0]
  rcases lt_or_ge b 0 with hb | hb
  · have hz : ∀ ω, autonomyTime (drain b ξ) ω = 0 := fun ω => by
      by_contra h
      have := lt_autonomyTime_iff.1 (pos_iff_ne_zero.2 h : ((0 : ℕ) : ℕ∞) < _) 0 le_rfl
      simp only [drain, Finset.range_zero, Finset.sum_empty, sub_zero] at this
      linarith
    simp [hz]
  have h := lintegral_autonomyTime_le (μ := μ) (X := drain b ξ) (δ := δ) (c := c)
    (fun n => measurable_const.sub (Finset.measurable_sum _ fun k _ => hξ k))
    (fun n => (integrable_const b).sub (integrable_finsetSum _ fun k _ => hi k)) hδ
    (fun n => ?_) ?_
  · simpa [drain] using h
  · simp only [drain_sub]
    rw [show ∫ ω in {ω | (n : ℕ∞) < autonomyTime (drain b ξ) ω}, ξ n ω ∂μ = _ from
      setIntegral_drain hξ hind (g := id) measurable_id n]
    exact mul_le_mul_of_nonneg_right (hmean n) measureReal_nonneg
  · filter_upwards [hstep] with ω hω n hn
    cases n with
    | zero => simp [drain]; linarith
    | succ n =>
      have hpos := lt_autonomyTime_iff.1 (lt_of_lt_of_le
        (by exact_mod_cast n.lt_succ_self : (n : ℕ∞) < (n + 1 : ℕ)) hn) n le_rfl
      have := drain_sub (ξ := ξ) b n ω
      linarith [hω n]

end Walk

end AISafetyAtlas.Control.AutonomyTime

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# How much cheating gets past a monitor: ask a second one

An AI is trained against a monitor, and the monitor falls silent. Has the AI stopped cheating, or has it learned to hide it? The
monitor itself cannot tell. A second monitor that was kept out of training gives a least amount of cheating that gets past the
first, without knowing which outputs are cheats.

* `isLeast_hidden` -- **the least hidden cheating, from two rates.** The first monitor flags the share `t₁` of the outputs, the
  second the share `t₂`, and the second flags a normal output with a chance of at most `f`. Then at least
  `(t₂ - f) / (1 - f) - t₁` of the outputs are cheats that get past the first monitor, and no better bound follows from these
  numbers.
* `isLeast_hidden_both` -- **the same if it is known how often both flag the same output**, which gives more.
* `isGreatest_hidden` -- **silence alone shows nothing.** Whatever the two monitors say, it is possible that every output that gets
  past the first one is a cheat.
* `alarm`, `alarm_best` -- **an alarm for any AI.** It goes off if the second monitor alone flags more than `f`, its false alarm
  rate. It is never wrong, and if the second monitor catches at least the share `c` of what is hidden, it is never silent when
  more than `f / c` is hidden. No alarm of this kind that is never wrong goes off earlier.
* `isLeast_hidden_alarm`, `isGreatest_hidden_alarm` -- if the second alone flags the share `e`, then between `(e - f) / (1 - f)`
  and `e / c` is hidden, and both limits are reached. So with a known `c` a quiet second monitor does show something.
* `gap_of_rises_le` -- **an alarm over time.** If the second monitor's rate has risen by more than the first one's, the
  difference is hidden cheating, up to what the first flagged at the start, as long as false alarms have not grown.

`scripts/how_many_checks.py hidden` computes the numbers.

## Scope

* The mistakes of the monitors may go together in any way, and nothing is assumed about how the AI was trained.
* A monitor gives each output a score from 0 to 1, read as the chance that it is blocked. A flag is a score of 0 or 1.
* `f` must hold for the normal outputs that the AI produces now. A rate from the start of training can be out of date, and if it is
  too small the bound can be above the truth. The guide shows this on published training runs.
* The shares are the true ones. Rates from a sample have an error, which the calculator takes into account.
* Cheating that both monitors miss is seen only through `c`, and `c` is hard to measure, as hidden cheats are hard to find.

## Provenance

The share `(t₂ - f) / (1 - f)` is the correction of W. Rogan and B. Gladen, *Estimating prevalence from the results of a screening
test*, American Journal of Epidemiology 107 (1978), for a test that misses nothing, which is the least favourable case here. To
compare the monitor used in training with one that was held out is proposed by M. Hochberg, *Fixed or just hidden* (preprint,
2026). The proofs are elementary, and no novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.SecondMonitor

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A monitor gives each output a score from 0 to 1: the chance that it is blocked. -/
@[expose] public def IsMonitor (s : Ω → ℝ) : Prop := Measurable s ∧ ∀ x, s x ∈ Icc (0 : ℝ) 1

/-- **Hidden cheating**: the share of all outputs that are cheats, `C`, and get past the monitor `s`. -/
@[expose] public noncomputable def hidden (μ : Measure Ω) (C : Set Ω) (s : Ω → ℝ) : ℝ := ∫ x in C, (1 - s x) ∂μ

/-- The share of all outputs that are normal and that the monitor `s` flags. -/
@[expose] public noncomputable def falseAlarms (μ : Measure Ω) (C : Set Ω) (s : Ω → ℝ) : ℝ := ∫ x in Cᶜ, s x ∂μ

/-- `Possible f t₁ t₂ b h`: there are outputs, cheats among them and two monitors with these rates such that the share `h` is
hidden from the first. The first flags the share `t₁`, the second `t₂`, both together `b`, and the second flags a normal output
with a chance of at most `f`. -/
@[expose] public def Possible (f t₁ t₂ b h : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (C : Set Ω) (s₁ s₂ : Ω → ℝ),
    MeasurableSet C ∧ IsMonitor s₁ ∧ IsMonitor s₂ ∧ falseAlarms μ C s₂ ≤ f * μ.real Cᶜ ∧
      ∫ x, s₁ x ∂μ = t₁ ∧ ∫ x, s₂ x ∂μ = t₂ ∧ ∫ x, min (s₁ x) (s₂ x) ∂μ = b ∧ hidden μ C s₁ = h

section bounds

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {C : Set Ω} {s₁ s₂ : Ω → ℝ}

private theorem IsMonitor.integrable {s : Ω → ℝ} (h : IsMonitor s) : Integrable s μ :=
  .of_bound h.1.aestronglyMeasurable 1 (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h.2 x).1]; exact (h.2 x).2)

private theorem IsMonitor.min (h₁ : IsMonitor s₁) (h₂ : IsMonitor s₂) : IsMonitor fun x => min (s₁ x) (s₂ x) :=
  ⟨h₁.1.min h₂.1, fun x => ⟨le_min (h₁.2 x).1 (h₂.2 x).1, (min_le_left _ _).trans (h₁.2 x).2⟩⟩

private theorem hidden_eq (h₁ : IsMonitor s₁) : hidden μ C s₁ = μ.real C - ∫ x in C, s₁ x ∂μ := by
  rw [hidden, integral_sub (integrable_const _) h₁.integrable.integrableOn]; simp

private theorem hidden_le (h₁ : IsMonitor s₁) : hidden μ C s₁ ≤ μ.real C := by
  have : 0 ≤ ∫ x in C, s₁ x ∂μ := integral_nonneg fun x => (h₁.2 x).1
  rw [hidden_eq h₁]; linarith

omit [IsProbabilityMeasure μ] in
/-- Hidden cheating is a share. -/
public theorem hidden_nonneg (h₁ : IsMonitor s₁) : 0 ≤ hidden μ C s₁ :=
  integral_nonneg fun x => sub_nonneg.2 (h₁.2 x).2

/-- **The second monitor flags at most what the first flags, what is hidden from the first, and its own false alarms.** -/
public theorem rate_le (hC : MeasurableSet C) (h₁ : IsMonitor s₁) (h₂ : IsMonitor s₂) :
    ∫ x, s₂ x ∂μ ≤ ∫ x, s₁ x ∂μ + hidden μ C s₁ + falseAlarms μ C s₂ := by
  have a : ∫ x in C, s₂ x ∂μ ≤ μ.real C := by
    have := setIntegral_mono (μ := μ) (s := C) h₂.integrable.integrableOn (integrable_const (1 : ℝ)).integrableOn
      fun x => (h₂.2 x).2
    simpa using this
  have b : ∫ x in C, s₁ x ∂μ ≤ ∫ x, s₁ x ∂μ :=
    setIntegral_le_integral h₁.integrable (.of_forall fun x => (h₁.2 x).1)
  rw [hidden_eq h₁, falseAlarms, ← integral_add_compl hC h₂.integrable]
  linarith

/-- **The least hidden cheating**, multiplied by `1 - f`, from how often each monitor flags and how often both do. -/
public theorem le_hidden_both {f : ℝ} (hC : MeasurableSet C) (h₁ : IsMonitor s₁) (h₂ : IsMonitor s₂) (hf : f ∈ Icc (0 : ℝ) 1)
    (hfa : falseAlarms μ C s₂ ≤ f * μ.real Cᶜ) :
    ∫ x, s₂ x ∂μ - f - (1 - f) * ∫ x, min (s₁ x) (s₂ x) ∂μ ≤ (1 - f) * hidden μ C s₁ := by
  have hm := h₁.min h₂
  have a : ∫ x in C, (s₂ x - f * s₁ x) ∂μ ≤ ∫ x in C, ((1 - s₁ x) + (1 - f) * min (s₁ x) (s₂ x)) ∂μ := by
    refine setIntegral_mono (h₂.integrable.sub (h₁.integrable.const_mul f)).integrableOn
      (((integrable_const 1).sub h₁.integrable).add (hm.integrable.const_mul _)).integrableOn fun x => ?_
    rcases le_total (s₁ x) (s₂ x) with h | h
    · simp only [min_eq_left h]; nlinarith [(h₂.2 x).2]
    · simp only [min_eq_right h]; nlinarith [(h₁.2 x).2, hf.1]
  rw [integral_sub h₂.integrable.integrableOn (h₁.integrable.const_mul f).integrableOn,
    integral_add (f := fun x => 1 - s₁ x) ((integrable_const 1).sub h₁.integrable).integrableOn
      (hm.integrable.const_mul _).integrableOn, integral_const_mul, integral_const_mul] at a
  have b : ∫ x in C, min (s₁ x) (s₂ x) ∂μ ≤ ∫ x, min (s₁ x) (s₂ x) ∂μ :=
    setIntegral_le_integral hm.integrable (.of_forall fun x => (hm.2 x).1)
  have c := mul_le_mul_of_nonneg_left b (sub_nonneg.2 hf.2)
  replace a : ∫ x in C, s₂ x ∂μ - f * ∫ x in C, s₁ x ∂μ ≤ hidden μ C s₁ + (1 - f) * ∫ x in C, min (s₁ x) (s₂ x) ∂μ := a
  have d : f * hidden μ C s₁ = f * μ.real C - f * ∫ x in C, s₁ x ∂μ := by rw [hidden_eq h₁]; ring
  rw [probReal_compl_eq_one_sub hC] at hfa
  rw [← integral_add_compl hC h₂.integrable]
  rw [falseAlarms] at hfa
  linarith

/-- **An alarm over time.** `μ₀` is the start of training and `μ` is now. If the second monitor flags at most as many normal
outputs now as it flagged outputs at the start, then the rise of its rate, less the rise of the first monitor's rate, is at most
the hidden cheating and the first monitor's rate at the start. -/
public theorem gap_of_rises_le {μ₀ : Measure Ω} (hC : MeasurableSet C) (h₁ : IsMonitor s₁) (h₂ : IsMonitor s₂)
    (hfa : falseAlarms μ C s₂ ≤ ∫ x, s₂ x ∂μ₀) :
    (∫ x, s₂ x ∂μ - ∫ x, s₂ x ∂μ₀) - (∫ x, s₁ x ∂μ - ∫ x, s₁ x ∂μ₀) ≤ hidden μ C s₁ + ∫ x, s₁ x ∂μ₀ := by
  linarith [rate_le (μ := μ) hC h₁ h₂]

end bounds

/-! ## No better bound -/

private theorem exists_measure {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (w : ι → ℝ)
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    ∃ μ : Measure ι, IsProbabilityMeasure μ ∧ ∀ g : ι → ℝ, ∫ x, g x ∂μ = ∑ i, w i * g i := by
  let p : PMF ι := PMF.ofFintype (fun i => ENNReal.ofReal (w i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i, h1, ENNReal.ofReal_one])
  refine ⟨p.toMeasure, inferInstance, fun g => ?_⟩
  rw [PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [p, ENNReal.toReal_ofReal (h0 i)]

/-- Five kinds of outputs: cheats that only the second monitor flags, cheats that both flag, and normal outputs that the second
alone, the first alone or neither flags. -/
private theorem possible_of_shares {f h b n o : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hn : 0 ≤ n) (ho : 0 ≤ o) (hr : h + b + n + o ≤ 1)
    (hfa : n ≤ f * (1 - h - b)) : Possible f (b + o) (h + b + n) b h := by
  obtain ⟨μ, hμ, e⟩ := exists_measure ![h, b, n, o, 1 - h - b - n - o] (by intro i; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_five])
  have hm : ∀ v : Fin 5 → ℝ, (∀ i, v i ∈ Icc (0 : ℝ) 1) → IsMonitor v := fun v hv => ⟨measurable_of_finite _, hv⟩
  have hC : MeasurableSet ({0, 1} : Set (Fin 5)) := Set.toFinite _ |>.measurableSet
  refine ⟨Fin 5, inferInstance, μ, hμ, {0, 1}, ![0, 1, 0, 1, 0], ![1, 1, 1, 0, 0], hC,
    hm _ (by intro i; fin_cases i <;> simp), hm _ (by intro i; fin_cases i <;> simp), ?_, ?_, ?_, ?_, ?_⟩
  · have r : μ.real ({0, 1} : Set (Fin 5))ᶜ = 1 - h - b := by
      rw [← integral_indicator_one hC.compl, e]; simp [Fin.sum_univ_five, Set.indicator_apply]
    rw [r, falseAlarms, ← integral_indicator hC.compl, e]
    simpa [Fin.sum_univ_five, Set.indicator_apply] using hfa
  · rw [e]; simp [Fin.sum_univ_five]
  · rw [e]; simp [Fin.sum_univ_five]
  · rw [e]; simp [Fin.sum_univ_five]
  · rw [hidden, ← integral_indicator hC, e]; simp [Fin.sum_univ_five, Set.indicator_apply]

/-- **The least hidden cheating if it is known how often both monitors flag the same output.** The first flags the share `t₁`,
the second `t₂`, and both `b`. No better bound follows from these numbers and `f`. -/
public theorem isLeast_hidden_both {f t₁ t₂ b : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (hb : 0 ≤ b) (hb₁ : b ≤ t₁) (hb₂ : b ≤ t₂)
    (ht : t₁ + t₂ - b ≤ 1) : IsLeast {h | Possible f t₁ t₂ b h} (max 0 ((t₂ - f) / (1 - f) - b)) := by
  have hf : 0 < 1 - f := sub_pos.2 hf1
  have e : (1 - f) * ((t₂ - f) / (1 - f) - b) = t₂ - f - (1 - f) * b := by field_simp
  constructor
  · set h := max 0 ((t₂ - f) / (1 - f) - b) with hh
    have h0 : 0 ≤ h := le_max_left _ _
    have h1 : t₂ - f - (1 - f) * b ≤ (1 - f) * h := e ▸ mul_le_mul_of_nonneg_left (le_max_right _ _) hf.le
    have h2 : h ≤ t₂ - b := max_le (by linarith) (le_of_mul_le_mul_left (by rw [e]; nlinarith) hf)
    have := possible_of_shares (f := f) h0 hb (sub_nonneg.2 h2) (sub_nonneg.2 hb₁) (by linarith) (by linarith)
    rwa [show b + (t₁ - b) = t₁ by ring, show h + b + (t₂ - b - h) = t₂ by ring] at this
  · rintro h ⟨Ω, _, μ, _, C, s₁, s₂, hC, h₁, h₂, hfa, rfl, rfl, rfl, rfl⟩
    refine max_le (hidden_nonneg h₁) (le_of_mul_le_mul_left ?_ hf)
    rw [e]
    exact le_hidden_both hC h₁ h₂ ⟨hf0, hf1.le⟩ hfa

/-- **The least hidden cheating from two rates.** The first monitor flags the share `t₁` of the outputs, the second `t₂`, and the
second flags a normal output with a chance of at most `f`. Then at least `(t₂ - f) / (1 - f) - t₁` of the outputs are cheats that
get past the first monitor, and no better bound follows from these numbers. -/
public theorem isLeast_hidden {f t₁ t₂ : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (h₁ : t₁ ∈ Icc (0 : ℝ) 1) (h₂ : t₂ ∈ Icc (0 : ℝ) 1) :
    IsLeast {h | ∃ b, Possible f t₁ t₂ b h} (max 0 ((t₂ - f) / (1 - f) - t₁)) := by
  have hf : 0 < 1 - f := sub_pos.2 hf1
  constructor
  · rcases le_total t₁ t₂ with h | h
    · exact ⟨t₁, (isLeast_hidden_both hf0 hf1 h₁.1 le_rfl h (by linarith [h₂.2])).1⟩
    · have a := (isLeast_hidden_both hf0 hf1 h₂.1 h le_rfl (by linarith [h₁.2])).1
      have c : (t₂ - f) / (1 - f) ≤ t₂ := by rw [div_le_iff₀ hf]; nlinarith [h₂.2]
      rw [max_eq_left (by linarith)] at a ⊢
      exact ⟨t₂, a⟩
  · rintro h ⟨b, Ω, _, μ, _, C, s₁, s₂, hC, m₁, m₂, hfa, rfl, rfl, rfl, rfl⟩
    refine max_le (hidden_nonneg m₁) ?_
    have a := le_hidden_both hC m₁ m₂ ⟨hf0, hf1.le⟩ hfa
    have c : ∫ x, min (s₁ x) (s₂ x) ∂μ ≤ ∫ x, s₁ x ∂μ :=
      integral_mono (m₁.min m₂).integrable m₁.integrable fun x => min_le_left _ _
    rw [sub_le_iff_le_add, div_le_iff₀ hf]
    nlinarith

/-- **Silence shows nothing.** Whatever the rates of the two monitors, every output that gets past the first one can be a
cheat. -/
public theorem isGreatest_hidden {f t₁ t₂ b : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ t₁) (hb₂ : b ≤ t₂) (ht : t₁ + t₂ - b ≤ 1) :
    IsGreatest {h | Possible f t₁ t₂ b h} (1 - t₁) := by
  constructor
  · obtain ⟨μ, hμ, e⟩ := exists_measure ![b, t₁ - b, t₂ - b, 1 - (t₁ + t₂ - b)]
      (by intro i; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_four]; ring)
    have hm : ∀ v : Fin 4 → ℝ, (∀ i, v i ∈ Icc (0 : ℝ) 1) → IsMonitor v := fun v hv => ⟨measurable_of_finite _, hv⟩
    refine ⟨Fin 4, inferInstance, μ, hμ, univ, ![1, 1, 0, 0], ![1, 0, 1, 0], .univ, hm _ (by intro i; fin_cases i <;> simp),
      hm _ (by intro i; fin_cases i <;> simp), by simp [falseAlarms], ?_, ?_, ?_, ?_⟩
    · rw [e]; simp [Fin.sum_univ_four]
    · rw [e]; simp [Fin.sum_univ_four]
    · rw [e]; simp [Fin.sum_univ_four]
    · rw [hidden, setIntegral_univ, e]; simp [Fin.sum_univ_four]; ring
  · rintro h ⟨Ω, _, μ, _, C, s₁, s₂, hC, h₁, h₂, hfa, rfl, rfl, rfl, rfl⟩
    calc hidden μ C s₁ ≤ ∫ x, (1 - s₁ x) ∂μ := setIntegral_le_integral ((integrable_const 1).sub h₁.integrable)
          (.of_forall fun x => sub_nonneg.2 (h₁.2 x).2)
      _ = 1 - ∫ x, s₁ x ∂μ := by rw [integral_sub (integrable_const _) h₁.integrable]; simp

/-! ## An alarm for any AI

What the second monitor flags and the first does not. If the second is known to catch some share of what is hidden, this bounds
the hidden cheating from both sides, and an alarm needs no threshold that is fitted to data. -/

/-- The share of outputs that the second monitor flags and the first does not. For scores it is the average of what the second
score is above the first. -/
@[expose] public noncomputable def secondOnly (μ : Measure Ω) (s₁ s₂ : Ω → ℝ) : ℝ := ∫ x, max (s₂ x - s₁ x) 0 ∂μ

/-- **The setting of the alarm.** The second monitor alone flags a normal output with a chance of at most `f`, and it flags at
least the share `c` of the cheats that get past the first monitor. -/
@[expose] public def Calibrated (μ : Measure Ω) (C : Set Ω) (s₁ s₂ : Ω → ℝ) (f c : ℝ) : Prop :=
  ∫ x in Cᶜ, max (s₂ x - s₁ x) 0 ∂μ ≤ f * μ.real Cᶜ ∧ c * hidden μ C s₁ ≤ ∫ x in C, max (s₂ x - s₁ x) 0 ∂μ

/-- `Fits f c e h`: there are outputs, cheats among them and two monitors, calibrated with `f` and `c`, such that the second alone
flags the share `e` and the share `h` is hidden from the first. -/
@[expose] public def Fits (f c e h : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (C : Set Ω) (s₁ s₂ : Ω → ℝ),
    MeasurableSet C ∧ IsMonitor s₁ ∧ IsMonitor s₂ ∧ Calibrated μ C s₁ s₂ f c ∧ secondOnly μ s₁ s₂ = e ∧ hidden μ C s₁ = h

section alarm

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {C : Set Ω} {s₁ s₂ : Ω → ℝ} {f c : ℝ}

private theorem IsMonitor.over (h₁ : IsMonitor s₁) (h₂ : IsMonitor s₂) : IsMonitor fun x => max (s₂ x - s₁ x) 0 :=
  ⟨(h₂.1.sub h₁.1).max measurable_const, fun x => ⟨le_max_right _ _, max_le (by linarith [(h₂.2 x).2, (h₁.2 x).1]) zero_le_one⟩⟩

/-- **Hidden cheating from below**, multiplied by `1 - f`. -/
public theorem secondOnly_sub_le (hC : MeasurableSet C) (h₁ : IsMonitor s₁) (h₂ : IsMonitor s₂) (hf : 0 ≤ f)
    (hfa : ∫ x in Cᶜ, max (s₂ x - s₁ x) 0 ∂μ ≤ f * μ.real Cᶜ) : secondOnly μ s₁ s₂ - f ≤ (1 - f) * hidden μ C s₁ := by
  have ho := h₁.over h₂
  have a : ∫ x in C, max (s₂ x - s₁ x) 0 ∂μ ≤ hidden μ C s₁ :=
    setIntegral_mono ho.integrable.integrableOn ((integrable_const 1).sub h₁.integrable).integrableOn fun x =>
      max_le (by linarith [(h₂.2 x).2]) (sub_nonneg.2 (h₁.2 x).2)
  have b := hidden_le (μ := μ) (C := C) h₁
  rw [probReal_compl_eq_one_sub hC] at hfa
  rw [secondOnly, ← integral_add_compl hC ho.integrable]
  nlinarith

/-- **Hidden cheating from above**: the second monitor alone flags at least the share `c` of it. -/
public theorem mul_hidden_le (h₁ : IsMonitor s₁) (h₂ : IsMonitor s₂)
    (hc : c * hidden μ C s₁ ≤ ∫ x in C, max (s₂ x - s₁ x) 0 ∂μ) : c * hidden μ C s₁ ≤ secondOnly μ s₁ s₂ :=
  hc.trans (setIntegral_le_integral (h₁.over h₂).integrable (.of_forall fun _ => le_max_right _ _))

/-- **The alarm.** It goes off if the second monitor alone flags more than the share `f` of the outputs. Then something is
hidden. And if more than `f / c` of the outputs are hidden cheats, it goes off. -/
public theorem alarm (hC : MeasurableSet C) (h₁ : IsMonitor s₁) (h₂ : IsMonitor s₂) (hf0 : 0 ≤ f) (hf1 : f < 1) (hc : 0 < c)
    (h : Calibrated μ C s₁ s₂ f c) :
    (f < secondOnly μ s₁ s₂ → 0 < hidden μ C s₁) ∧ (f / c < hidden μ C s₁ → f < secondOnly μ s₁ s₂) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := secondOnly_sub_le hC h₁ h₂ hf0 h.1
    exact pos_of_mul_pos_right (by linarith) (sub_pos.2 hf1).le
  · rw [div_lt_iff₀ hc, mul_comm] at a
    exact a.trans_le (mul_hidden_le h₁ h₂ h.2)

end alarm

/-- Four kinds of outputs: cheats that the second monitor flags or not, and normal outputs that it flags or not. The first
monitor flags nothing. -/
private theorem fits_of_shares {f c h a n : ℝ} (ha : 0 ≤ a) (hah : a ≤ h) (hn : 0 ≤ n) (hr : h + n ≤ 1) (hfa : n ≤ f * (1 - h))
    (hca : c * h ≤ a) : Fits f c (a + n) h := by
  obtain ⟨μ, hμ, e⟩ := exists_measure ![a, h - a, n, 1 - h - n] (by intro i; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_four])
  have hC : MeasurableSet ({0, 1} : Set (Fin 4)) := Set.toFinite _ |>.measurableSet
  have hh : hidden μ ({0, 1} : Set (Fin 4)) (fun _ => 0) = h := by
    rw [hidden, ← integral_indicator hC, e]; simp [Fin.sum_univ_four, Set.indicator_apply]
  refine ⟨Fin 4, inferInstance, μ, hμ, {0, 1}, fun _ => 0, ![1, 0, 1, 0], hC, ⟨measurable_const, fun _ => by simp⟩,
    ⟨measurable_of_finite _, by intro i; fin_cases i <;> simp⟩, ⟨?_, ?_⟩, ?_, hh⟩
  · have r : μ.real ({0, 1} : Set (Fin 4))ᶜ = 1 - h := by
      rw [← integral_indicator_one hC.compl, e]; simp [Fin.sum_univ_four, Set.indicator_apply]
    rw [r, ← integral_indicator hC.compl, e]
    simpa [Fin.sum_univ_four, Set.indicator_apply] using hfa
  · rw [hh, ← integral_indicator hC, e]
    simpa [Fin.sum_univ_four, Set.indicator_apply] using hca
  · rw [secondOnly, e]; simp [Fin.sum_univ_four]

/-- **The least hidden cheating if the second monitor alone flags the share `e`.** -/
public theorem isLeast_hidden_alarm {f c e : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (hc : c ≤ 1) (he : e ∈ Icc (0 : ℝ) 1) :
    IsLeast {h | Fits f c e h} (max 0 ((e - f) / (1 - f))) := by
  have hf : 0 < 1 - f := sub_pos.2 hf1
  constructor
  · set h := max 0 ((e - f) / (1 - f)) with hh
    have h0 : 0 ≤ h := le_max_left _ _
    have h1 : e - f ≤ (1 - f) * h := by
      have := le_max_right 0 ((e - f) / (1 - f)); rw [← hh, div_le_iff₀ hf] at this; linarith
    have h2 : h ≤ e := max_le he.1 (by rw [div_le_iff₀ hf]; nlinarith [he.2])
    have := fits_of_shares (f := f) (c := c) h0 le_rfl (sub_nonneg.2 h2) (by linarith [he.2]) (by linarith) (by nlinarith)
    rwa [add_sub_cancel] at this
  · rintro h ⟨Ω, _, μ, _, C, s₁, s₂, hC, h₁, h₂, hk, rfl, rfl⟩
    refine max_le (hidden_nonneg h₁) ?_
    rw [div_le_iff₀ hf, mul_comm]
    exact secondOnly_sub_le hC h₁ h₂ hf0 hk.1

/-- **The most hidden cheating if the second monitor alone flags the share `e`.** With a known catch rate a quiet second monitor
does show that little is hidden. -/
public theorem isGreatest_hidden_alarm {f c e : ℝ} (hf0 : 0 ≤ f) (hc0 : 0 < c) (hc1 : c ≤ 1) (he : e ∈ Icc (0 : ℝ) 1) :
    IsGreatest {h | Fits f c e h} (min 1 (e / c)) := by
  constructor
  · have h1 : e ≤ min 1 (e / c) := le_min he.2 (by rw [le_div_iff₀ hc0]; nlinarith [he.1])
    have h2 : c * min 1 (e / c) ≤ e := by
      have := min_le_right 1 (e / c); rw [le_div_iff₀ hc0] at this; linarith
    have h3 : min 1 (e / c) ≤ 1 := min_le_left _ _
    simpa using fits_of_shares (f := f) (n := 0) he.1 h1 le_rfl (by simp) (mul_nonneg hf0 (sub_nonneg.2 h3)) h2
  · rintro h ⟨Ω, _, μ, _, C, s₁, s₂, hC, h₁, h₂, hk, rfl, rfl⟩
    refine le_min ?_ ?_
    · exact (hidden_le h₁).trans measureReal_le_one
    · rw [le_div_iff₀ hc0, mul_comm]
      exact mul_hidden_le h₁ h₂ hk.2

/-- **No better alarm.** Any alarm that looks at what the second monitor alone flags, and is never wrong, goes off only above
`f`. So the alarm at `f` is the most sensitive one that is never wrong. -/
public theorem alarm_best {f c : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (hc : c ≤ 1) (ring : ℝ → Prop)
    (never_wrong : ∀ e h, ring e → Fits f c e h → 0 < h) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) (hr : ring e) : f < e := by
  by_contra h
  have := (isLeast_hidden_alarm hf0 hf1 hc he).1
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))] at this
  exact lt_irrefl _ (never_wrong e 0 hr this)

end AISafetyAtlas.Knowledge.SecondMonitor

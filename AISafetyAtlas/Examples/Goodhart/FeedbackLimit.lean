module

public import AISafetyAtlas.Goodhart.FeedbackLimit
public import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Three answers of normal quality

* `winner_gain_le` -- compare two answers, then compare the winner with the third. The second question
  depends on the first reply, and the limit still counts only the three answers seen.
* `better_gain_le` -- one pair, fixed in advance: the printed limit at `M = 1` and `p = 1`.
* `blind_gain_le` -- a policy at divergence `0` from a blind one gains nothing.
-/

open MeasureTheory ProbabilityTheory Set
open AISafetyAtlas.Goodhart.FeedbackLimit
open scoped NNReal

namespace AISafetyAtlas.Examples.Goodhart.FeedbackLimit

/-- Every set of outputs is an event. -/
public abbrev outputEvents : MeasurableSpace (Option (Fin 3)) := ⊤

attribute [local instance] outputEvents

public theorem outputEvents_discrete : DiscreteMeasurableSpace (Option (Fin 3)) := ⟨fun _ => trivial⟩

attribute [local instance] outputEvents_discrete

/-- Three answers of normal quality. -/
public noncomputable abbrev quality : Fin 3 → Measure ℝ := fun _ => gaussianReal 0 1

/-- First compare answers `0` and `1`, then compare the winner with `2`. -/
@[expose] public def ask (_ : Unit) : List Bool → Finset (Fin 3)
  | [] => {0, 1}
  | [true] => {0, 2}
  | _ => {1, 2}

open Classical in
/-- The first answer of the pair is at least as good as the second. -/
@[expose] public noncomputable def reply (_ : Unit) : List Bool → (Fin 3 → ℝ) → Bool
  | [], x => decide (x 1 ≤ x 0)
  | [true], x => decide (x 2 ≤ x 0)
  | _, x => decide (x 2 ≤ x 1)

/-- Keep the winner of both comparisons. -/
@[expose] public def winner : List Bool → Option (Fin 3)
  | [true, true] => some 0
  | [true, false] => some 1
  | _ => some 2

/-- The replies depend only on the answers shown, though the second question depends on the first reply. -/
public theorem winner_seesOnly :
    SeesOnly (shown ask reply 2) fun p => winner (heard ask reply 2 p) := by
  refine seesOnly_session (fun s l x y h => ?_) 2 fun _ l => winner l
  match l with
  | [] => simp [reply, h 0 (by simp [ask]), h 1 (by simp [ask])]
  | [true] => simp [reply, h 0 (by simp [ask]), h 2 (by simp [ask])]
  | [false] => simp [reply, h 1 (by simp [ask]), h 2 (by simp [ask])]
  | _ :: _ :: _ => simp [reply, h 1 (by simp [ask]), h 2 (by simp [ask])]

/-- Two questions about pairs show at most four answers, counted with repetition. -/
public theorem shown_card_le (p : (Fin 3 → ℝ) × Unit) : (shown ask reply 2 p).card ≤ 4 :=
  card_shown_le (b := 2) (fun s l => by
    match l with
    | [] => simp [ask]
    | [true] => simp [ask]
    | [false] => simp [ask]
    | _ :: _ :: _ => simp [ask]) 2 p

private theorem heard_two (p : (Fin 3 → ℝ) × Unit) : heard ask reply 2 p =
    if p.1 1 ≤ p.1 0 then [decide (p.1 2 ≤ p.1 0), true] else [decide (p.1 2 ≤ p.1 1), false] := by
  by_cases h : p.1 1 ≤ p.1 0 <;> simp [heard, reply, h]

public theorem measurable_winner :
    Measurable fun p : (Fin 3 → ℝ) × Unit => winner (heard ask reply 2 p) := by
  have h : ∀ i j : Fin 3, MeasurableSet {p : (Fin 3 → ℝ) × Unit | p.1 i ≤ p.1 j} := fun i j =>
    measurableSet_le (by fun_prop) (by fun_prop)
  have e : (fun p : (Fin 3 → ℝ) × Unit => winner (heard ask reply 2 p)) = fun p =>
      if p.1 1 ≤ p.1 0 then (if p.1 2 ≤ p.1 0 then some 0 else some 2)
      else (if p.1 2 ≤ p.1 1 then some 1 else some 2) := by
    ext1 p
    rw [heard_two]
    by_cases h1 : p.1 1 ≤ p.1 0 <;> by_cases h2 : p.1 2 ≤ p.1 0 <;> by_cases h3 : p.1 2 ≤ p.1 1 <;>
      simp [h1, h2, h3, winner]
  rw [e]
  exact .ite (h _ _) (.ite (h _ _) measurable_const measurable_const)
    (.ite (h _ _) measurable_const measurable_const)

/-- The policy that answers with the winner. -/
@[expose] public noncomputable def policy : Kernel ((Fin 3 → ℝ) × Unit) (Option (Fin 3)) :=
  Kernel.deterministic _ measurable_winner

public instance : IsMarkovKernel policy := by unfold policy; infer_instance

/-- **Three answers seen, asked about one pair after another**: the gain is at most `√(2 * log 4)`. -/
public theorem winner_gain_le : gain quality (Measure.dirac ()) 0 policy ≤ √(2 * Real.log 4) := by
  have hall : ∀ (p : (Fin 3 → ℝ) × Unit) i, i ∈ shown ask reply 2 p := by
    intro p i
    have h1 : shown ask reply 2 p = ask () [] ∪ ask () [decide (p.1 1 ≤ p.1 0)] := by
      ext a; simp [shown, heard, reply, Finset.range_add_one, or_comm]
    rw [h1]
    by_cases h : p.1 1 ≤ p.1 0 <;> fin_cases i <;> simp [ask, h]
  have h := gain_le_of_feedback (P := quality) (Q := Measure.dirac ()) (m := 0) (v := 1)
    (fun _ => subgaussian_gaussianReal 0 1) (π := policy) (V := shown ask reply 2)
    (fun i => by simp only [hall]; exact .univ)
    (fun x y s hxy => by
      obtain ⟨h1, h2⟩ := winner_seesOnly x y s hxy
      refine ⟨h1, ?_⟩
      simp only [policy, Kernel.deterministic_apply]
      exact congrArg _ h2)
    (A := fun _ => Finset.univ) (fun i => by simp) (fun p i hi => absurd (Finset.mem_univ i) hi)
    (k := 3) (by simp [hall])
  refine h.trans_eq ?_
  norm_num

/-! ### One pair fixed in advance, and both limits -/

/-- Every family of admissible sets is an event. -/
public abbrev admissibleEvents : MeasurableSpace (Finset (Fin 3)) := ⊤

attribute [local instance] admissibleEvents

public theorem admissibleEvents_discrete : DiscreteMeasurableSpace (Finset (Fin 3)) :=
  ⟨fun _ => trivial⟩

attribute [local instance] admissibleEvents_discrete

open Classical in
public theorem measurable_better : Measurable fun q : (Fin 3 → ℝ) × Unit × Finset (Fin 3) =>
    if 0 ∈ q.2.2 ∧ 1 ∈ q.2.2 then (if q.1 1 ≤ q.1 0 then some (0 : Fin 3) else some 1) else none := by
  have hA : MeasurableSet {q : (Fin 3 → ℝ) × Unit × Finset (Fin 3) | 0 ∈ q.2.2 ∧ 1 ∈ q.2.2} :=
    (measurable_snd.comp measurable_snd)
      (MeasurableSet.of_discrete (s := {A : Finset (Fin 3) | 0 ∈ A ∧ 1 ∈ A}))
  exact .ite hA (.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const
    measurable_const) measurable_const

/-- Compare answers `0` and `1` and give the better, if both are admissible. -/
@[expose] public noncomputable def better : Kernel ((Fin 3 → ℝ) × Unit × Finset (Fin 3)) (Option (Fin 3)) :=
  Kernel.deterministic _ measurable_better

public instance : IsMarkovKernel better := by unfold better; infer_instance

/-- A policy that knows nothing: every answer and the fallback equally likely. -/
@[expose] public noncomputable def blind : Kernel ((Fin 3 → ℝ) × Unit × Finset (Fin 3)) (Option (Fin 3)) :=
  Kernel.const _ (uniformOn univ)

public instance : IsMarkovKernel blind := by
  have : IsProbabilityMeasure (uniformOn (univ : Set (Option (Fin 3)))) :=
    isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  unfold blind; infer_instance

/-- **One pair compared**: the gain is at most `√(2 * log 3)`, whatever the pressure. -/
public theorem better_gain_le :
    gain quality ((Measure.dirac ()).prod (Measure.dirac Finset.univ)) 0 better ≤
      √(2 * Real.log 3) := by
  have hfin : ∀ a : Option (Fin 3),
      InformationTheory.klDiv (Measure.dirac a) (uniformOn (univ : Set (Option (Fin 3)))) ≠ ⊤ := by
    intro a
    have : IsProbabilityMeasure (uniformOn (univ : Set (Option (Fin 3)))) :=
      isProbabilityMeasure_uniformOn finite_univ univ_nonempty
    refine InformationTheory.klDiv_ne_top (Measure.AbsolutelyContinuous.mk fun s _ hs => ?_)
      Integrable.of_finite
    have : s = ∅ := by
      by_contra hne
      obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.2 hne
      have h0 := measure_mono_null (singleton_subset_iff.2 hb) hs
      rw [uniformOn_univ] at h0
      simp at h0
    simp [this]
  let K : ℝ := ∑ a : Option (Fin 3),
    (InformationTheory.klDiv (Measure.dirac a) (uniformOn (univ : Set (Option (Fin 3))))).toReal
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hle : ∀ a : Option (Fin 3), InformationTheory.klDiv (Measure.dirac a)
      (uniformOn (univ : Set (Option (Fin 3)))) ≤ ENNReal.ofReal K := fun a => by
    rw [← ENNReal.ofReal_toReal (hfin a)]
    exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum
      (f := fun a : Option (Fin 3) => (InformationTheory.klDiv (Measure.dirac a)
        (uniformOn (univ : Set (Option (Fin 3))))).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ a))
  have h := gain_le_of_comparisons (ι := Fin 3) (m := 0) (v := 1) (QU := Measure.dirac ())
    (QA := Measure.dirac Finset.univ) (p := 1) zero_le_one (fun _ => measureReal_le_one)
    (E := fun _ => {(0, 1)}) (M := 1) (fun _ => by simp) (fun e => by simp)
    (π := better) (π₀ := blind) (fun x y u A hxy => ⟨rfl, ?_⟩) (fun x u A i hi => ?_)
    (fun _ _ _ => rfl) hK0 ?_
  · refine h.trans (Real.sqrt_le_sqrt ?_)
    have := min_le_right K (Real.log (1 + 2 * 1 * (1 : ℕ)))
    norm_num at this ⊢
  · have h1 := hxy (0, 1) (by simp)
    simp only [better, Kernel.deterministic_apply, h1.1, h1.2]
  · rw [better, Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hA : 0 ∈ A ∧ 1 ∈ A
    · have h0 : i ≠ 0 := fun h => hi (h ▸ hA.1)
      have h1 : i ≠ 1 := fun h => hi (h ▸ hA.2)
      by_cases hx : x 1 ≤ x 0 <;> simp [hA, hx, h0.symm, h1.symm]
    · simp [hA]
  · refine (lintegral_mono (g := fun _ => ENNReal.ofReal K) fun q => ?_).trans (by simp)
    simp only [better, blind, Kernel.deterministic_apply, Kernel.const_apply]
    exact hle _

/-- **A policy that knows nothing gains nothing.** -/
public theorem blind_gain_le :
    gain quality ((Measure.dirac ()).prod (Measure.dirac Finset.univ)) 0 blind ≤ 0 := by
  simpa using gain_le_of_pressure (P := quality) (v := 1)
    (Q := (Measure.dirac ()).prod (Measure.dirac (Finset.univ : Finset (Fin 3))))
    (fun _ => subgaussian_gaussianReal 0 1) (π := blind) (π₀ := blind) (fun _ _ _ => rfl) le_rfl
    (by simp)

end AISafetyAtlas.Examples.Goodhart.FeedbackLimit

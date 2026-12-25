/-
Copyright (c) 2026 AI Safety Formalization Atlas contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Aumann's agreement theorem on any probability space

Written in this repository, beside the vendored `PaperLib.Probability.Decision.AumannAgreement`,
which treats finite state spaces.

The setting is that of R. J. Aumann, *Agreeing to Disagree*, Annals of Statistics 4 (1976),
pages 1236 and 1237: a probability space, two partitions whose coarsest common refinement consists
of events of nonzero probability, and an event that is common knowledge at `ω` when it contains the
cell of `ω` in the finest common coarsening. A partition is a `Setoid`; in the order on setoids the
common refinement is `r₁ ⊓ r₂` and the common coarsening is `r₁ ⊔ r₂`.

* `agreement_of_measure_ne_zero`: the Proposition on page 1237.
-/

public section

open MeasureTheory Set

namespace FormalPapers.Agreement

variable {Ω : Type*}

/-- The cell of `ω` in the partition `r`. -/
@[expose] def cell (r : Setoid Ω) (ω : Ω) : Set Ω := {ω' | r ω ω'}

theorem mem_cell_self (r : Setoid Ω) (ω : Ω) : ω ∈ cell r ω := r.refl' ω

theorem cell_eq_of_rel {r : Setoid Ω} {a b : Ω} (h : r a b) : cell r a = cell r b := by
  ext x
  exact ⟨fun hx ↦ r.trans' (r.symm' h) hx, fun hx ↦ r.trans' h hx⟩

/-- If the posterior of `A` is `q` on every cell inside a union `K` of cells, then
`μ (A ∩ K) = q * μ K`. -/
theorem measure_inter_eq_mul [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {r : Setoid Ω} (hm : ∀ ω, MeasurableSet (cell r ω)) (hpos : ∀ ω, μ (cell r ω) ≠ 0)
    {K A : Set Ω} (hK : ∀ ω ∈ K, cell r ω ⊆ K) {q : ENNReal}
    (hq : ∀ ω ∈ K, μ (A ∩ cell r ω) / μ (cell r ω) = q) :
    μ (A ∩ K) = q * μ K := by
  let c : Quotient r → Set Ω := fun x ↦ cell r x.out
  have hdisj : Pairwise (Function.onFun Disjoint c) := by
    intro x y hxy
    refine Set.disjoint_left.2 fun ω hx hy ↦ hxy ?_
    have h : r x.out y.out := r.trans' hx (r.symm' hy)
    simpa using Quotient.sound h
  have hcount : Countable (Quotient r) := by
    have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := c)
      (fun x ↦ hm _) hdisj
    have huniv : {x : Quotient r | 0 < μ (c x)} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ pos_iff_ne_zero.2 (hpos _)
    rw [huniv] at h
    exact Set.countable_univ_iff.1 h
  let I : Set (Quotient r) := {x | x.out ∈ K}
  have hKU : K = ⋃ x : I, c x := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · intro hω
      have hrel : r ω (Quotient.mk r ω).out := r.symm' (Quotient.mk_out ω)
      exact ⟨⟨Quotient.mk r ω, hK ω hω hrel⟩, r.symm' hrel⟩
    · rintro ⟨x, hx⟩
      exact hK _ x.2 hx
  have hdisjI : Pairwise (Function.onFun Disjoint fun x : I ↦ c x) :=
    fun x y hxy ↦ hdisj fun h ↦ hxy (Subtype.ext h)
  have hcell (x : I) : μ (A ∩ c x) = q * μ (c x) := by
    rw [← hq _ x.2]
    exact (ENNReal.div_mul_cancel (hpos _) (measure_ne_top μ _)).symm
  have hA : μ (A ∩ K) = ∑' x : I, μ (A ∩ c x) := by
    have h := measure_iUnion (μ := μ.restrict A) hdisjI fun x ↦ hm _
    rw [← hKU, Measure.restrict_apply (hKU ▸ MeasurableSet.iUnion fun x : I ↦ hm _)] at h
    rw [Set.inter_comm, h]
    exact tsum_congr fun x ↦ by rw [Measure.restrict_apply (hm _), Set.inter_comm]
  rw [hA, tsum_congr hcell, ENNReal.tsum_mul_left,
    ← measure_iUnion hdisjI fun x ↦ hm _, ← hKU]

/-- **Agreement theorem** (Aumann 1976, Proposition, page 1237). Two agents share the prior `μ`
and have information partitions `r₁` and `r₂` whose common refinement has no null cell. If it is
common knowledge at `ω` that their posteriors for `A` are `q₁` and `q₂`, then `q₁ = q₂`. -/
theorem agreement_of_measure_ne_zero [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r₁ r₂ : Setoid Ω}
    (hm₁ : ∀ ω, MeasurableSet (cell r₁ ω)) (hm₂ : ∀ ω, MeasurableSet (cell r₂ ω))
    (hpos : ∀ ω, μ (cell (r₁ ⊓ r₂) ω) ≠ 0) (A : Set Ω) (ω : Ω) {q₁ q₂ : ENNReal}
    (hq₁ : cell (r₁ ⊔ r₂) ω ⊆ {ω' | μ (A ∩ cell r₁ ω') / μ (cell r₁ ω') = q₁})
    (hq₂ : cell (r₁ ⊔ r₂) ω ⊆ {ω' | μ (A ∩ cell r₂ ω') / μ (cell r₂ ω') = q₂}) :
    q₁ = q₂ := by
  have hle₁ : ∀ a b, r₁ a b → (r₁ ⊔ r₂) a b := fun a b h ↦ (le_sup_left : r₁ ≤ r₁ ⊔ r₂) h
  have hle₂ : ∀ a b, r₂ a b → (r₁ ⊔ r₂) a b := fun a b h ↦ (le_sup_right : r₂ ≤ r₁ ⊔ r₂) h
  have hpos₁ (a : Ω) : μ (cell r₁ a) ≠ 0 := fun h ↦
    hpos a (measure_mono_null (fun _ hb ↦ (inf_le_left : r₁ ⊓ r₂ ≤ r₁) hb) h)
  have hpos₂ (a : Ω) : μ (cell r₂ a) ≠ 0 := fun h ↦
    hpos a (measure_mono_null (fun _ hb ↦ (inf_le_right : r₁ ⊓ r₂ ≤ r₂) hb) h)
  have h₁ := measure_inter_eq_mul hm₁ hpos₁ (K := cell (r₁ ⊔ r₂) ω) (A := A)
    (fun a ha b hb ↦ (r₁ ⊔ r₂).trans' ha (hle₁ a b hb)) hq₁
  have h₂ := measure_inter_eq_mul hm₂ hpos₂ (K := cell (r₁ ⊔ r₂) ω) (A := A)
    (fun a ha b hb ↦ (r₁ ⊔ r₂).trans' ha (hle₂ a b hb)) hq₂
  have hK : μ (cell (r₁ ⊔ r₂) ω) ≠ 0 := fun h ↦
    hpos₁ ω (measure_mono_null (fun b hb ↦ hle₁ ω b hb) h)
  exact (ENNReal.mul_left_inj hK (measure_ne_top μ _)).1 (h₁.symm.trans h₂)

/-! ### An example

Two fair bits. The first agent sees the first, the second agent the second, and the event is that the
bits are equal. Each agent gives it probability `1 / 2` whatever they see. -/

/-- The first agent sees the first bit. -/
@[expose] def seesFirst : Setoid (Bool × Bool) := Setoid.ker Prod.fst

/-- The second agent sees the second bit. -/
@[expose] def seesSecond : Setoid (Bool × Bool) := Setoid.ker Prod.snd

/-- Two fair bits. -/
@[expose] noncomputable def fairBits : Measure (Bool × Bool) := (4 : ENNReal)⁻¹ • Measure.count

/-- The bits are equal. -/
@[expose] def bitsEqual : Set (Bool × Bool) := {x | x.1 = x.2}

private theorem count_pair {a b : Bool × Bool} (h : a ≠ b) :
    Measure.count ({a, b} : Set (Bool × Bool)) = 2 := by
  rw [show ({a, b} : Set (Bool × Bool)) = ↑({a, b} : Finset (Bool × Bool)) by simp,
    Measure.count_apply_finset, Finset.card_pair h]
  rfl

private theorem posterior {s t : Set (Bool × Bool)} {a b c : Bool × Bool} (hs : s = {a})
    (ht : t = {b, c}) (h : b ≠ c) : fairBits s / fairBits t = 1 / 2 := by
  rw [hs, ht, fairBits, Measure.smul_apply, Measure.smul_apply, count_pair h,
    Measure.count_singleton, smul_eq_mul, smul_eq_mul,
    ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]

/-- The hypotheses of the theorem hold for the two agents. -/
example : fairBits univ = 1 ∧ (∀ ω, fairBits (cell (seesFirst ⊓ seesSecond) ω) ≠ 0) ∧
    (∀ ω, fairBits (bitsEqual ∩ cell seesFirst ω) / fairBits (cell seesFirst ω) = 1 / 2) ∧
    ∀ ω, fairBits (bitsEqual ∩ cell seesSecond ω) / fairBits (cell seesSecond ω) = 1 / 2 := by
  refine ⟨?_, fun ω h ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_⟩
  · simp only [fairBits, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
    rw [ENat.card_eq_coe_fintype_card]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  · have h0 : fairBits {ω} ≠ 0 := by simp [fairBits]
    exact h0 (measure_mono_null (singleton_subset_iff.2 (mem_cell_self _ ω)) h)
  · refine posterior (a := (ω.1, ω.1)) (b := (ω.1, true)) (c := (ω.1, false)) ?_ ?_ (by simp)
    · ext ⟨a, b⟩
      change (a = b ∧ ω.1 = a) ↔ _
      rcases ω with ⟨c, d⟩; revert a b c; simp
    · ext ⟨a, b⟩
      change ω.1 = a ↔ _
      rcases ω with ⟨c, d⟩; revert a b c; simp
  · refine posterior (a := (ω.2, ω.2)) (b := (true, ω.2)) (c := (false, ω.2)) ?_ ?_ (by simp)
    · ext ⟨a, b⟩
      change (a = b ∧ ω.2 = b) ↔ _
      rcases ω with ⟨c, d⟩; revert a b d; simp
    · ext ⟨a, b⟩
      change ω.2 = b ↔ _
      rcases ω with ⟨c, d⟩; revert a b d; simp

end FormalPapers.Agreement

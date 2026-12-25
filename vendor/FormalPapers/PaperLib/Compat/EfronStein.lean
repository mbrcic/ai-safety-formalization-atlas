/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Efron-Stein inequality

Excerpt of `TauCeti/Probability/Concentration/EfronStein.lean`: only
`TauCeti.Probability.efronStein`, with its statement and proof unchanged. The lemmas on section
variances come from `TauCeti/Probability/Moments/Variance.lean`. The two-factor bound that file
proves for all measurable functions is replaced by a private lemma for square-integrable ones, with
a shorter proof, which is all that `efronStein` needs.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace MeasureTheory.MeasurePreserving

open ProbabilityTheory
open scoped ENNReal

/-- The variance is invariant under composition with a measure-preserving measurable embedding. -/
theorem evariance_fun_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {e : Ω → Ω'} (he : MeasurePreserving e μ ν)
    (hem : MeasurableEmbedding e) (f : Ω' → ℝ) :
    ProbabilityTheory.evariance (fun x => f (e x)) μ = ProbabilityTheory.evariance f ν := by
  rw [evariance, evariance, he.integral_comp hem f]
  exact he.lintegral_comp_emb hem fun y => ‖f y - ∫ y', f y' ∂ν‖ₑ ^ 2

end MeasureTheory.MeasurePreserving

namespace TauCeti.Probability

universe u

section ProdSections

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α} {π : Measure β}
  {F : α × β → ℝ}

/-- The extended variances, under an s-finite measure, of the sections in the second coordinate
of a measurable function on a product form a measurable function of the first coordinate. -/
theorem measurable_evariance_prod_right [SFinite π] (hF : Measurable F) :
    Measurable fun a => evariance (fun w => F (a, w)) π := by
  have hm : StronglyMeasurable fun a => ∫ w, F (a, w) ∂π :=
    hF.stronglyMeasurable.integral_prod_right'
  simpa only [evariance] using
    Measurable.lintegral_prod_right' (f := fun p : α × β => ‖F p - ∫ w, F (p.1, w) ∂π‖ₑ ^ 2)
      ((hF.sub (hm.measurable.comp measurable_fst)).enorm.pow_const 2)

/-- For a square-integrable function on a product of probability spaces: the section means are
square-integrable, the section variances are integrable with the expected integral, and almost
every section is square-integrable. -/
private theorem section_facts [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (hF : MemLp F 2 (ν.prod π)) :
    MemLp (fun a => ∫ w, F (a, w) ∂π) 2 ν ∧
      (Integrable (fun a => Var[fun w => F (a, w); π]) ν ∧
        ∫ a, Var[fun w => F (a, w); π] ∂ν =
          (∫ p, F p ^ 2 ∂(ν.prod π)) - ∫ a, (∫ w, F (a, w) ∂π) ^ 2 ∂ν) ∧
      ∀ᵐ a ∂ν, MemLp (fun w => F (a, w)) 2 π := by
  have hsq := hF.integrable_sq
  have hsec : ∀ᵐ a ∂ν, MemLp (fun w => F (a, w)) 2 π := by
    filter_upwards [hsq.prod_right_ae, hF.1.prodMk_left] with a ha hma
    exact (memLp_two_iff_integrable_sq hma).2 ha
  have hvar : ∀ᵐ a ∂ν, Var[fun w => F (a, w); π] =
      (∫ w, F (a, w) ^ 2 ∂π) - (∫ w, F (a, w) ∂π) ^ 2 := by
    filter_upwards [hsec] with a ha
    exact variance_eq_sub ha
  have hmm : AEStronglyMeasurable (fun a => ∫ w, F (a, w) ∂π) ν := hF.1.integral_prod_right'
  have hm : Integrable (fun a => (∫ w, F (a, w) ∂π) ^ 2) ν := by
    refine hsq.integral_prod_left.mono' (hmm.pow 2) ?_
    filter_upwards [hvar] with a ha
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [variance_nonneg (fun w => F (a, w)) π]
  refine ⟨(memLp_two_iff_integrable_sq hmm).2 hm,
    ⟨(hsq.integral_prod_left.sub hm).congr (hvar.mono fun a ha => ha.symm), ?_⟩, hsec⟩
  rw [integral_congr_ae hvar, integral_sub hsq.integral_prod_left hm, integral_prod _ hsq]

private theorem lintegral_evariance_eq [IsProbabilityMeasure π]
    (h : Integrable (fun a => Var[fun w => F (a, w); π]) ν)
    (hs : ∀ᵐ a ∂ν, MemLp (fun w => F (a, w)) 2 π) :
    ∫⁻ a, evariance (fun w => F (a, w)) π ∂ν =
      ENNReal.ofReal (∫ a, Var[fun w => F (a, w); π] ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall fun a => variance_nonneg _ _)]
  exact lintegral_congr_ae (hs.mono fun a ha => (ofReal_variance ha).symm)

/-- Two-factor Efron-Stein inequality for a square-integrable function of two independent
coordinates. -/
private theorem evariance_prod_le_of_memLp [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (hF : MemLp F 2 (ν.prod π)) :
    evariance F (ν.prod π) ≤ ∫⁻ a, evariance (fun w => F (a, w)) π ∂ν +
      ∫⁻ w, evariance (fun a => F (a, w)) ν ∂π := by
  have hFs : MemLp (fun p : β × α => F (p.2, p.1)) 2 (π.prod ν) :=
    hF.comp_measurePreserving Measure.measurePreserving_swap
  obtain ⟨hm, hA, hAs⟩ := section_facts hF
  obtain ⟨hn, hB, hBs⟩ := section_facts hFs
  have hint := hF.integrable one_le_two
  have hM : ∫ a, ∫ w, F (a, w) ∂π ∂ν = ∫ p, F p ∂(ν.prod π) := (integral_prod F hint).symm
  have hM' : ∫ w, ∫ a, F (a, w) ∂ν ∂π = ∫ p, F p ∂(ν.prod π) := (integral_prod_symm F hint).symm
  -- Jensen's inequality for the sections centred in the first coordinate.
  have hG : MemLp (fun p : α × β => F p - ∫ a, F (a, p.2) ∂ν) 2 (ν.prod π) :=
    hF.sub (hn.comp_measurePreserving measurePreserving_snd)
  have hGA := (section_facts hG).2.1.2
  have hGsw := hG.integrable_sq
  have hmeanG : ∀ᵐ a ∂ν, ∫ w, (F (a, w) - ∫ a', F (a', w) ∂ν) ∂π =
      (∫ w, F (a, w) ∂π) - ∫ p, F p ∂(ν.prod π) := by
    filter_upwards [hint.prod_right_ae] with a ha
    rw [integral_sub ha (hn.integrable one_le_two), hM']
  have hjensen : ∫ a, ((∫ w, F (a, w) ∂π) - ∫ p, F p ∂(ν.prod π)) ^ 2 ∂ν ≤
      ∫ p, (F p - ∫ a, F (a, p.2) ∂ν) ^ 2 ∂(ν.prod π) := by
    have h0 : 0 ≤ ∫ a, Var[fun w => F (a, w) - ∫ a', F (a', w) ∂ν; π] ∂ν :=
      integral_nonneg fun a => variance_nonneg _ _
    rw [hGA, integral_congr_ae (hmeanG.mono fun a ha => congrArg (· ^ 2) ha)] at h0
    linarith
  have hvm : Var[fun a => ∫ w, F (a, w) ∂π; ν] =
      ∫ a, ((∫ w, F (a, w) ∂π) - ∫ p, F p ∂(ν.prod π)) ^ 2 ∂ν := by
    rw [variance_eq_integral hm.aemeasurable, hM]
  have hB' : ∫ w, Var[fun a => F (a, w); ν] ∂π =
      ∫ p, (F p - ∫ a, F (a, p.2) ∂ν) ^ 2 ∂(ν.prod π) := by
    rw [integral_prod_symm (fun p : α × β => (F p - ∫ a, F (a, p.2) ∂ν) ^ 2) hGsw]
    refine integral_congr_ae (hBs.mono fun w hw => ?_)
    exact variance_eq_integral hw.aemeasurable
  have hreal : Var[F; ν.prod π] ≤ (∫ a, Var[fun w => F (a, w); π] ∂ν) +
      ∫ w, Var[fun a => F (a, w); ν] ∂π := by
    have h1 := variance_eq_sub hF
    have h2 := variance_eq_sub hm
    rw [hM] at h2
    simp only [Pi.pow_apply] at h1 h2
    rw [hA.2, hB', h1]
    linarith
  have hlA := lintegral_evariance_eq (F := F) hA.1 hAs
  have hlB := lintegral_evariance_eq (F := fun p : β × α => F (p.2, p.1)) hB.1 hBs
  rw [hlA, hlB, ← ofReal_variance hF, ← ENNReal.ofReal_add
    (integral_nonneg fun a => variance_nonneg _ _) (integral_nonneg fun a => variance_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal hreal

end ProdSections

/-- The variance of `f` in coordinate `i`, with the other coordinates frozen at `x`, is a
measurable function of `x`. -/
theorem measurable_evariance_update {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) (i : ι) [SFinite (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) :
    Measurable fun x => evariance (fun y => f (Function.update x i y)) (μ i) :=
  measurable_evariance_prod_right (π := μ i)
    (F := fun p : (∀ i, α i) × α i => f (Function.update p.1 i p.2)) (hf.comp measurable_update')

/-- The Efron–Stein inequality on `Measure.pi` over `Fin 0`. -/
private theorem efronStein_zero {α : Fin 0 → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} :
    evariance f (Measure.pi μ) ≤
      ∑ i, ∫⁻ x, evariance (fun y => f (Function.update x i y)) (μ i) ∂Measure.pi μ := by
  have hc : ∀ ω, ∫ x, f x ∂Measure.pi μ = f ω := fun ω => by
    have hconst : f = fun _ => f ω := funext fun x => by rw [Subsingleton.elim x ω]
    rw [hconst]
    simp
  have h0 : ∀ ω, ‖f ω - f default‖ₑ ^ 2 = 0 := fun ω => by
    rw [Subsingleton.elim ω default]
    simp
  rw [evariance, hc default]
  simp [h0]

/-- The average, over the remaining coordinates, of the variance in coordinate `0` is the `i = 0`
term of the Efron–Stein sum. -/
private theorem lintegral_evariance_piFinSuccAbove_symm_zero {n : ℕ} {α : Fin (n + 1) → Type u}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) :
    ∫⁻ w, evariance (fun a => f ((MeasurableEquiv.piFinSuccAbove α 0).symm (a, w))) (μ 0)
        ∂(Measure.pi fun j => μ (Fin.succAbove 0 j)) =
      ∫⁻ x, evariance (fun y => f (Function.update x 0 y)) (μ 0) ∂Measure.pi μ := by
  have hGp : Measurable fun p => evariance (fun y => f (Function.update
      ((MeasurableEquiv.piFinSuccAbove α 0).symm p) 0 y)) (μ 0) :=
    (measurable_evariance_update μ 0 hf).comp (MeasurableEquiv.piFinSuccAbove α 0).symm.measurable
  rw [← ((measurePreserving_piFinSuccAbove μ 0).symm _).lintegral_comp_emb
      (MeasurableEquiv.piFinSuccAbove α 0).symm.measurableEmbedding,
    lintegral_prod _ hGp.aemeasurable]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.update_insertNth]
  rw [lintegral_const, measure_univ, mul_one]

/-- The Efron–Stein inequality on `Measure.pi` over `Fin n`. -/
private theorem efronStein_fin : ∀ {n : ℕ} {α : Fin n → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ},
    Measurable f → MemLp f 2 (Measure.pi μ) →
    evariance f (Measure.pi μ) ≤
      ∑ i, ∫⁻ x, evariance (fun y => f (Function.update x i y)) (μ i) ∂Measure.pi μ
  | 0, _, _, μ, _, _, _, _ => efronStein_zero μ
  | n + 1, α, _, μ, _, f, hf, hL => by
    -- Split off coordinate `0`: `e` identifies `∀ i, α i` with
    -- `α 0 × ∀ j, α (succAbove 0 j)`.
    set e := MeasurableEquiv.piFinSuccAbove α 0 with he
    have mp : MeasurePreserving e (Measure.pi μ)
        ((μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))) :=
      measurePreserving_piFinSuccAbove μ 0
    have mps := mp.symm e
    set F : α 0 × (∀ j, α (Fin.succAbove 0 j)) → ℝ := fun p => f (e.symm p) with hFdef
    have hFm : Measurable F := hf.comp e.symm.measurable
    have hFL : MemLp F 2 ((μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))) :=
      hL.comp_measurePreserving mps
    set G : Fin (n + 1) → (∀ i, α i) → ℝ≥0∞ :=
      fun i x => evariance (fun y => f (Function.update x i y)) (μ i) with hGdef
    have hGm : ∀ i, Measurable (G i) := fun i => measurable_evariance_update μ i hf
    have hEv : evariance f (Measure.pi μ) =
        evariance F ((μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))) :=
      (mps.evariance_fun_comp e.symm.measurableEmbedding f).symm
    have hG : ∀ (j : Fin n) (a : α 0) (w : ∀ j, α (Fin.succAbove 0 j)),
        evariance (fun y => F (a, Function.update w j y)) (μ (Fin.succAbove 0 j)) =
          G (Fin.succAbove 0 j) (e.symm (a, w)) := fun j a w => by
      simp only [hFdef, hGdef, he, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_update]
    have hslice := (section_facts hFL).2.2
    have hGp : ∀ j, Measurable fun p => G j (e.symm p) := fun j =>
      (hGm j).comp e.symm.measurable
    -- Step 2: the induction hypothesis handles the remaining coordinates, slice by slice.
    have h1 : ∫⁻ a, evariance (fun w => F (a, w)) (Measure.pi fun j => μ (Fin.succAbove 0 j))
          ∂(μ 0) ≤ ∑ j : Fin n, ∫⁻ x, G (Fin.succAbove 0 j) x ∂Measure.pi μ := by
      calc _ ≤ ∫⁻ a, ∑ j : Fin n, ∫⁻ w, G (Fin.succAbove 0 j) (e.symm (a, w))
              ∂(Measure.pi fun j => μ (Fin.succAbove 0 j)) ∂(μ 0) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hslice] with a ha
            have := efronStein_fin (α := fun j => α (Fin.succAbove 0 j))
              (fun j => μ (Fin.succAbove 0 j)) (f := fun w => F (a, w))
              (hFm.comp measurable_prodMk_left) ha
            simpa only [hG] using this
        _ = ∑ j : Fin n, ∫⁻ a, ∫⁻ w, G (Fin.succAbove 0 j) (e.symm (a, w))
              ∂(Measure.pi fun j => μ (Fin.succAbove 0 j)) ∂(μ 0) :=
            lintegral_finsetSum' _ fun j _ =>
              (Measurable.lintegral_prod_right' (hGp _)).aemeasurable
        _ = _ := Finset.sum_congr rfl fun j _ => by
            rw [← mps.lintegral_comp_emb e.symm.measurableEmbedding,
              lintegral_prod _ (hGp _).aemeasurable]
    -- Step 3: the first-coordinate term is the `i = 0` summand.
    have h2 := lintegral_evariance_piFinSuccAbove_symm_zero μ hf
    calc evariance f (Measure.pi μ) = evariance F _ := hEv
      _ ≤ _ := evariance_prod_le_of_memLp hFL
      _ ≤ (∑ j : Fin n, ∫⁻ x, G (Fin.succAbove 0 j) x ∂Measure.pi μ) +
          ∫⁻ x, G 0 x ∂Measure.pi μ := add_le_add h1 h2.le
      _ = ∑ i, ∫⁻ x, G i x ∂Measure.pi μ := by rw [Fin.sum_univ_succAbove _ 0, add_comm]

/-- **The Efron–Stein inequality** on `Measure.pi` over a finite index type: for a square
integrable measurable function `f` of independent coordinates, the variance of `f` is at most the
sum over `i` of the average variance of `f` in coordinate `i` with the other coordinates frozen. -/
theorem efronStein {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type u}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ)) :
    evariance f (Measure.pi μ) ≤
      ∑ i, ∫⁻ x, evariance (fun y => f (Function.update x i y)) (μ i) ∂Measure.pi μ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let Φ := MeasurableEquiv.piCongrLeft α e
  have mp : MeasurePreserving Φ (Measure.pi fun k => μ (e k)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  have hupd : ∀ (k : Fin (Fintype.card ι)) (y : ∀ k, α (e k)) (v : α (e k)),
      Φ (Function.update y k v) = Function.update (Φ y) (e k) v := by
    intro k y v
    simpa [Φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] using
      Function.piCongrLeft'_symm_update α e.symm y k v
  have hEv : evariance (fun x => f (Φ x)) (Measure.pi fun k => μ (e k)) =
      evariance f (Measure.pi μ) := mp.evariance_fun_comp Φ.measurableEmbedding f
  have hterm : ∀ k : Fin (Fintype.card ι),
      ∫⁻ y, evariance (fun v => f (Φ (Function.update y k v))) (μ (e k))
          ∂Measure.pi (fun k => μ (e k)) =
        ∫⁻ x, evariance (fun v => f (Function.update x (e k) v)) (μ (e k)) ∂Measure.pi μ := by
    intro k
    simp_rw [hupd]
    exact mp.lintegral_comp_emb Φ.measurableEmbedding
      (fun x => evariance (fun v => f (Function.update x (e k) v)) (μ (e k)))
  calc evariance f (Measure.pi μ)
      = evariance (fun x => f (Φ x)) (Measure.pi fun k => μ (e k)) := hEv.symm
    _ ≤ ∑ k, ∫⁻ y, evariance (fun v => f (Φ (Function.update y k v))) (μ (e k))
          ∂Measure.pi (fun k => μ (e k)) :=
        efronStein_fin (α := fun k => α (e k)) (fun k => μ (e k)) (f := fun x => f (Φ x))
          (hf.comp Φ.measurable) (hL.comp_measurePreserving mp)
    _ = ∑ k, ∫⁻ x, evariance (fun v => f (Function.update x (e k) v)) (μ (e k)) ∂Measure.pi μ :=
        Finset.sum_congr rfl fun k _ => hterm k
    _ = ∑ i, ∫⁻ x, evariance (fun y => f (Function.update x i y)) (μ i) ∂Measure.pi μ :=
        Equiv.sum_comp e fun i =>
          ∫⁻ x, evariance (fun y => f (Function.update x i y)) (μ i) ∂Measure.pi μ

end TauCeti.Probability

module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import PaperLib.Compat.KullbackLeibler
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Shannon Entropy, Chain Rule, Strong Subadditivity, and Fano's Inequality

Conditional discrete Shannon entropy on finite alphabets, conditional mutual information, binary and
$n$-tuple chain rules, mutual information bridge, strong subadditivity, conditional data processing,
and Fano's sharp $q$-ary estimation error lower bound.

## Main declarations
- `condEntropyReal`, `condEntropyRVReal`, `condMutualInfoRVReal`, `condEntropyReal_eq_zero_iff`,
  `condEntropyRVReal_eq_zero_iff`, `shannonEntropyRVReal_prod_eq_right`,
  `condEntropyRVReal_prod_left`, `shannonEntropyRVReal_pi_fin`, `toReal_mutualInfo_eq`,
  `toReal_mutualInfoRV_eq_sub_condEntropyRVReal`, `condEntropyRVReal_le_shannonEntropyRVReal`,
  `condMutualInfoRVReal_nonneg`, `condMutualInfoRVReal_eq_zero_iff`,
  `condEntropyRVReal_le_comp_right`, `condEntropyRVReal_le_qaryEntropy`,
  `div_log_card_sub_one_le_error`, `log_card_sub_toReal_mutualInfoRV_le_qaryEntropy`.
-/
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory
section MarginalHelpers
variable {X Y : Type*}
private lemma measureReal_eq_sum_singleton [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) :
    μ.real S = ∑ x : X, S.indicator (fun a ↦ μ.real {a}) x := by
  classical
  conv_lhs => rw [show S = ((Finset.univ.filter (· ∈ S) : Finset X) : Set X) by ext x; simp]
  rw [Measure.real, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx, Measure.real]

private lemma sum_measureReal_singleton_eq_one [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ∑ x : X, μ.real {x} = 1 := by
  simpa only [Set.indicator_univ, probReal_univ] using
    (measureReal_eq_sum_singleton μ Set.univ).symm

private lemma snd_apply_singleton_eq_sum [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) (y : Y) : ρ.snd {y} = ∑ x : X, ρ {(x, y)} := by
  rw [Measure.snd_apply (measurableSet_singleton y), show Prod.snd ⁻¹' ({y} : Set Y) =
      ((Finset.univ ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
    ext ⟨x', y'⟩; simp [eq_comm], ← sum_measure_singleton, Finset.sum_product_right,
    Finset.sum_singleton]

private lemma snd_real_singleton_eq_sum [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (y : Y) : ρ.snd.real {y} = ∑ x : X, ρ.real {(x, y)} :=
  by rw [Measure.real, snd_apply_singleton_eq_sum,
       ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]; rfl

private lemma fst_real_singleton_eq_sum [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
    (x : X) : ρ.fst.real {x} = ∑ y : Y, ρ.real {(x, y)} := by
  rw [← Measure.snd_map_swap, snd_real_singleton_eq_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [Measure.real, Measure.map_apply measurable_swap (measurableSet_singleton _),
      show Prod.swap ⁻¹' ({(y, x)} : Set (Y × X)) = {(x, y)} by ext ⟨a, b⟩; simp [and_comm],
      Measure.real]

private lemma singleton_le_snd_real [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
    (x : X) (y : Y) : ρ.real {(x, y)} ≤ ρ.snd.real {y} := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [snd_real_singleton_eq_sum ρ y]; exact Finset.single_le_sum
    (f := fun x' ↦ ρ.real {(x', y)}) (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ x)

private lemma singleton_eq_zero_of_snd_real [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ρ : Measure (X × Y)} [IsFiniteMeasure ρ] {y : Y} (hy : ρ.snd.real {y} = 0) (x : X) :
    ρ.real {(x, y)} = 0 :=
  le_antisymm ((singleton_le_snd_real ρ x y).trans_eq hy) measureReal_nonneg

private lemma prod_real_singleton [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (ν : Measure Y) [SFinite ν] (x : X) (y : Y) :
    (μ.prod ν).real {(x, y)} = μ.real {x} * ν.real {y} := by
  rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
    Measure.real, Measure.real]

private lemma pmf_eq_pure_of_apply_eq_one {p : PMF X} {x₀ : X} (h1 : p x₀ = 1) :
    p = PMF.pure x₀ := by
  have hsupp := (p.apply_eq_one_iff x₀).1 h1; ext x; by_cases hx : x = x₀
  · subst hx; simp [h1]
  · simp [(p.apply_eq_zero_iff x).2 (by simp [hsupp, hx]), PMF.pure_apply, hx]

private lemma qaryEntropy_eq (q : ℕ) (p : ℝ) :
    Real.qaryEntropy q p = p * Real.log ((q : ℝ) - 1) + Real.binEntropy p := by
  let g : ℝ → ℝ := fun x ↦ Real.qaryEntropy q x - (x * Real.log ((q : ℝ) - 1) + Real.binEntropy x)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hd : ∀ x, x ≠ 0 → x ≠ 1 → HasDerivAt g 0 x := fun x hx0 hx1 ↦ by
    have h3 : HasDerivAt (fun y : ℝ ↦ y * Real.log ((q : ℝ) - 1)) (1 * Real.log ((q : ℝ) - 1)) x :=
      (hasDerivAt_id x).mul_const _
    exact ((Real.hasDerivAt_qaryEntropy (q := q) hx0 hx1).sub
      (h3.add (Real.hasDerivAt_binEntropy hx0 hx1))).congr_deriv (by ring)
  have hc : ∀ {s : Set ℝ}, Convex ℝ s → (∀ x ∈ interior s, x ≠ 0 ∧ x ≠ 1) →
      ∀ {x y}, x ∈ s → y ∈ s → g x = g y := fun {s} hs hi {x y} hx hy ↦ by
    have hdiff : DifferentiableOn ℝ g (interior s) := fun z hz ↦
      (hd z (hi z hz).1 (hi z hz).2).differentiableAt.differentiableWithinAt
    have hm := monotoneOn_of_deriv_nonneg hs hg.continuousOn hdiff fun z hz ↦
      (hd z (hi z hz).1 (hi z hz).2).deriv.ge
    have ha := antitoneOn_of_deriv_nonpos hs hg.continuousOn hdiff fun z hz ↦
      (hd z (hi z hz).1 (hi z hz).2).deriv.le
    rcases le_total x y with h | h <;>
      [exact le_antisymm (hm hx hy h) (ha hx hy h); exact le_antisymm (ha hy hx h) (hm hy hx h)]
  suffices g p = 0 by dsimp [g] at this; linarith
  rcases le_or_gt p 0 with hp0 | hp0
  · exact (hc (convex_Iic 0) (fun x hx ↦ by rw [interior_Iic, Set.mem_Iio] at hx; exact ⟨hx.ne,
      (hx.trans zero_lt_one).ne⟩) (y := 0) hp0 (Set.mem_Iic.2 le_rfl)).trans (by simp [g])
  rcases le_or_gt p 1 with hp1 | hp1
  · exact (hc (convex_Icc 0 1) (fun x hx ↦ by rw [interior_Icc, Set.mem_Ioo] at hx; exact ⟨hx.1.ne',
      hx.2.ne⟩) ⟨hp0.le, hp1⟩ ⟨le_rfl, zero_le_one⟩).trans (by simp [g])
  · exact (hc (convex_Ici 1) (fun x hx ↦ by rw [interior_Ici, Set.mem_Ioi] at hx; exact
      ⟨(zero_lt_one.trans hx).ne', hx.ne'⟩) (y := 1) (Set.mem_Ici.2 hp1.le)
        (Set.mem_Ici.2 le_rfl)).trans (by simp [g])
end MarginalHelpers
section Definitions
variable {Ω X Y Z X' Y' : Type*} [MeasurableSpace Ω]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype X'] [Fintype Y']
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace X'] [MeasurableSpace Y']
/-- Conditional Shannon entropy $H_{\mathrm{cond}}(\rho)$ of a joint measure on $X \times Y$. -/
def condEntropyReal (ρ : Measure (X × Y)) : ℝ :=
  ∑ y : Y, ∑ x : X, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)})

/-- Definitional unfolding of `condEntropyReal`. -/
lemma condEntropyReal_def (ρ : Measure (X × Y)) : condEntropyReal ρ =
    ∑ y : Y, ∑ x : X, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) := rfl

/-- Conditional Shannon entropy of the zero measure vanishes. -/
@[simp, grind =] theorem condEntropyReal_zero : condEntropyReal (0 : Measure (X × Y)) = 0 := by
  simp [condEntropyReal_def]

/-- Conditional Shannon entropy of a Dirac measure on `X × Y` vanishes. -/
@[simp, grind =] theorem condEntropyReal_dirac [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (z : X × Y) : condEntropyReal (Measure.dirac z) = 0 := by
  rw [condEntropyReal_def, show (Measure.dirac z).snd = Measure.dirac z.2 from
    Measure.map_dirac' measurable_snd z]
  refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hxy : (x, y) = z
  · subst hxy; simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]
  · simp [Measure.real, Measure.dirac_apply' z (measurableSet_singleton (x, y)),
      show z ∉ ({(x, y)} : Set (X × Y)) by simp [Ne.symm hxy]]

/-- Conditional Shannon entropy of a product probability measure `μ.prod ν` equals `H_ℝ(μ)`. -/
@[simp, grind =] theorem condEntropyReal_prod [MeasurableSingletonClass Y] (μ : Measure X)
    (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    condEntropyReal (μ.prod ν) = shannonEntropyReal μ := by
  rw [condEntropyReal_def, Measure.snd_prod, shannonEntropyReal_def]
  have hterm : ∀ (y : Y) (x : X),
      (μ.prod ν).real {(x, y)} * Real.log (ν.real {y} / (μ.prod ν).real {(x, y)}) =
        ν.real {y} * Real.negMulLog (μ.real {x}) := fun y x ↦ by
    rw [prod_real_singleton]
    by_cases hy : ν.real {y} = 0
    · simp [hy]
    · by_cases hx : μ.real {x} = 0
      · simp [hx]
      · rw [Real.log_div hy (mul_ne_zero hx hy), Real.log_mul hx hy, Real.negMulLog]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sum_measureReal_singleton_eq_one ν, one_mul]

/-- Conditional Shannon entropy $H_{P,\mathbb{R}}(U \mid V) = H_{\mathrm{cond}}((U, V)_\# P)$. -/
def condEntropyRVReal (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  condEntropyReal (P.map fun ω ↦ (U ω, V ω))

/-- Definitional unfolding of `condEntropyRVReal`. -/
lemma condEntropyRVReal_def (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyRVReal U V P = condEntropyReal (P.map fun ω ↦ (U ω, V ω)) := rfl

private lemma condEntropyReal_map_prodCongr [MeasurableSingletonClass X']
    [MeasurableSingletonClass Y'] (eX : X ≃ᵐ X') (eY : Y ≃ᵐ Y') (ρ : Measure (X × Y)) :
    condEntropyReal (ρ.map (eX.prodCongr eY)) = condEntropyReal ρ := by
  set e := eX.prodCongr eY
  have hsnd : ∀ y' : Y', (ρ.map e).snd.real {y'} = ρ.snd.real {eY.symm y'} := fun y' ↦ by
    have hmap : (ρ.map e).snd = ρ.snd.map eY := by
      rw [Measure.snd, Measure.map_map measurable_snd e.measurable,
        show Prod.snd ∘ (e : X × Y → X' × Y') = eY ∘ Prod.snd from rfl,
        ← Measure.map_map eY.measurable measurable_snd, ← Measure.snd]
    rw [hmap, Measure.real, Measure.real,
      Measure.map_apply eY.measurable (measurableSet_singleton y'),
      show eY ⁻¹' ({y'} : Set Y') = {eY.symm y'} by ext b; simp [eY.eq_symm_apply]]
  have hsing : ∀ (x' : X') (y' : Y'),
      (ρ.map e).real {(x', y')} = ρ.real {(eX.symm x', eY.symm y')} := fun x' y' ↦ by
    rw [Measure.real, Measure.real, Measure.map_apply e.measurable (measurableSet_singleton _),
      show e ⁻¹' ({(x', y')} : Set (X' × Y')) = {(eX.symm x', eY.symm y')} by
        ext z; simp [← e.eq_symm_apply]; rfl]
  rw [condEntropyReal_def, condEntropyReal_def]; simp_rw [hsnd, hsing]
  refine (Finset.sum_congr rfl fun y' _ ↦ eX.toEquiv.symm.sum_comp fun x ↦
    ρ.real {(x, eY.symm y')} * Real.log (ρ.snd.real {eY.symm y'} / ρ.real {(x, eY.symm y')})).trans
    (eY.toEquiv.symm.sum_comp fun y ↦
      ∑ x : X, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}))

/-- Conditional Shannon entropy is invariant under measurable equivalences on the first variable. -/
theorem condEntropyRVReal_comp_equiv_left [MeasurableSingletonClass X']
    [MeasurableSingletonClass Y] (e : X ≃ᵐ X') {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVReal (e ∘ U) V P = condEntropyRVReal U V P := by
  let e' := e.prodCongr (MeasurableEquiv.refl Y)
  rw [condEntropyRVReal_def, condEntropyRVReal_def, show (P.map fun ω ↦ ((e ∘ U) ω, V ω)) =
      (P.map fun ω ↦ (U ω, V ω)).map e' by
    rw [AEMeasurable.map_map_of_aemeasurable e'.measurable.aemeasurable (hU.prodMk hV)]; rfl,
    condEntropyReal_map_prodCongr]

/-- Invariance of `condEntropyRVReal` under measurable equivalences on the second variable. -/
theorem condEntropyRVReal_comp_equiv_right [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y'] (e : Y ≃ᵐ Y') {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVReal U (e ∘ V) P = condEntropyRVReal U V P := by
  let e' := (MeasurableEquiv.refl X).prodCongr e
  rw [condEntropyRVReal_def, condEntropyRVReal_def, show (P.map fun ω ↦ (U ω, (e ∘ V) ω)) =
      (P.map fun ω ↦ (U ω, V ω)).map e' by
    rw [AEMeasurable.map_map_of_aemeasurable e'.measurable.aemeasurable (hU.prodMk hV)]; rfl,
    condEntropyReal_map_prodCongr]

/-- Conditional mutual information $I_{P,\mathbb{R}}(U; V \mid W)$ of $U$ and $V$ given $W$. -/
def condMutualInfoRVReal (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) : ℝ :=
  condEntropyRVReal U W P + condEntropyRVReal V W P - condEntropyRVReal (fun ω ↦ (U ω, V ω)) W P

/-- Definitional unfolding of `condMutualInfoRVReal`. -/
lemma condMutualInfoRVReal_def (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) :
    condMutualInfoRVReal U V W P = condEntropyRVReal U W P + condEntropyRVReal V W P -
      condEntropyRVReal (fun ω ↦ (U ω, V ω)) W P := rfl

/-- Conditional mutual information is symmetric in its first two random-variable arguments. -/
theorem condMutualInfoRVReal_comm [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal U V W P = condMutualInfoRVReal V U W P := by
  have hswap : condEntropyRVReal (fun ω ↦ (V ω, U ω)) W P =
      condEntropyRVReal (fun ω ↦ (U ω, V ω)) W P := by
    change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (U ω, V ω)) W P = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm (hU.prodMk hV) hW
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def, hswap]; ring
end Definitions
section ChainRuleAndNonnegativity
variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype Z]
  [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]
/-- Measure chain rule $H_{\mathbb{R}}(\rho) = H_{\mathbb{R}}(\rho_Y) + H_{\mathrm{cond}}(\rho)$. -/
theorem shannonEntropyReal_eq_snd_add_condEntropyReal (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] :
    shannonEntropyReal ρ = shannonEntropyReal ρ.snd + condEntropyReal ρ := by
  rw [shannonEntropyReal_def, Fintype.sum_prod_type_right, shannonEntropyReal_def,
    condEntropyReal_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ρ.snd.real {y} = 0
  · simp [hy, singleton_eq_zero_of_snd_real hy]
  · rw [show Real.negMulLog (ρ.snd.real {y}) =
        ∑ x : X, ρ.real {(x, y)} * (-Real.log (ρ.snd.real {y})) by
        rw [← Finset.sum_mul, ← snd_real_singleton_eq_sum ρ y, Real.negMulLog]; ring,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxy : ρ.real {(x, y)} = 0
    · simp [hxy]
    · rw [Real.negMulLog, Real.log_div hy hxy]; ring

/-- Swapped measure chain rule for discrete Shannon entropy on $X \times Y$. -/
theorem shannonEntropyReal_eq_fst_add_condEntropyReal_swap (ρ : Measure (X × Y))
    [IsFiniteMeasure ρ] :
    shannonEntropyReal ρ = shannonEntropyReal ρ.fst + condEntropyReal (ρ.map Prod.swap) := by
  rw [← shannonEntropyReal_map_equiv MeasurableEquiv.prodComm ρ,
    show ρ.map MeasurableEquiv.prodComm = ρ.map Prod.swap from rfl,
    shannonEntropyReal_eq_snd_add_condEntropyReal, Measure.snd_map_swap]

private lemma toPMF_map_snd_apply {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (y : β) :
    ρ.toPMF.map Prod.snd y = ρ.snd {y} := by
  rw [show ρ.toPMF.map Prod.snd = ρ.snd.toPMF by
    rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map _ _ measurable_snd, ρ.toPMF_toMeasure,
      ρ.snd.toPMF_toMeasure]; rfl, Measure.toPMF_apply]

private lemma condEntropyReal_eq_sum_fiberCond (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    condEntropyReal ρ = ∑ y : Y, if hy : ρ.toPMF.map Prod.snd y ≠ 0 then
      (ρ.toPMF.map Prod.snd y).toReal * pmfShannonEntropyReal (ρ.toPMF.fiberCond Prod.snd y hy)
      else 0 := by
  have h1 : shannonEntropyReal ρ = pmfShannonEntropyReal ρ.toPMF := by
    conv_lhs => rw [← ρ.toPMF_toMeasure]; rw [shannonEntropyReal_toMeasure]
  have h2 : pmfShannonEntropyReal (ρ.toPMF.map Prod.snd) = shannonEntropyReal ρ.snd := by
    rw [PMF.ext fun y ↦ (toPMF_map_snd_apply ρ y).trans (ρ.snd.toPMF_apply y).symm,
      ← shannonEntropyReal_toMeasure, ρ.snd.toPMF_toMeasure]
  linarith [pmfShannonEntropyReal_grouping ρ.toPMF Prod.snd,
    shannonEntropyReal_eq_snd_add_condEntropyReal ρ]

/-- Conditional Shannon entropy of a probability measure on $X \times Y$ is nonnegative. -/
theorem condEntropyReal_nonneg (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    0 ≤ condEntropyReal ρ := by
  rw [condEntropyReal_eq_sum_fiberCond]; refine Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs with hy <;>
    [exact mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _); exact le_rfl]

/-- Conditional Shannon entropy $H_{P,\mathbb{R}}(U \mid V)$ is nonnegative. -/
theorem condEntropyRVReal_nonneg (U : Ω → X) (V : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ condEntropyRVReal U V P := by
  rw [condEntropyRVReal_def]
  by_cases h : AEMeasurable (fun ω ↦ (U ω, V ω)) P
  · have := Measure.isProbabilityMeasure_map h
    exact condEntropyReal_nonneg _
  · rw [Measure.map_of_not_aemeasurable h, condEntropyReal_zero]

/-- **Deterministic vanishing of `condEntropyReal`** on $X \times Y$. -/
theorem condEntropyReal_eq_zero_iff (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    condEntropyReal ρ = 0 ↔ ∀ y : Y, ρ.snd {y} ≠ 0 → ∃ x : X, ρ {(x, y)} = ρ.snd {y} := by
  rw [condEntropyReal_eq_sum_fiberCond, Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
    split_ifs with hy <;>
      [exact mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _); exact le_rfl]]
  refine ⟨fun h y hy ↦ ?_, fun h y _ ↦ ?_⟩
  · have hy' : ρ.toPMF.map Prod.snd y ≠ 0 := by rwa [toPMF_map_snd_apply]
    have h0 := h y (Finset.mem_univ y); rw [dif_pos hy', mul_eq_zero] at h0
    have hpos := (ENNReal.toReal_pos hy' ((ρ.toPMF.map Prod.snd).apply_ne_top y)).ne'
    obtain ⟨⟨x, y'⟩, hxy'⟩ := (pmfShannonEntropyReal_eq_zero_iff _).1 (h0.resolve_left hpos)
    have h1 : ρ.toPMF.fiberCond Prod.snd y hy' (x, y') = 1 := by simp [hxy']
    rw [PMF.fiberCond_apply, toPMF_map_snd_apply] at h1
    by_cases hyy : y' = y
    · subst hyy
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_of_mem,
        Measure.toPMF_apply] at h1
      exact ⟨x, by rw [← mul_one (ρ {(x, y')}), ← ENNReal.inv_mul_cancel hy (measure_ne_top _ _),
        ← mul_assoc, h1, one_mul]⟩
    · simp [Set.mem_preimage, Set.mem_singleton_iff, hyy] at h1
  · split_ifs with hy'
    · have hy : ρ.snd {y} ≠ 0 := by rwa [← toPMF_map_snd_apply]
      obtain ⟨x, hx⟩ := h y hy
      rw [pmf_eq_pure_of_apply_eq_one (p := ρ.toPMF.fiberCond Prod.snd y hy') (x₀ := (x, y))
        (by rw [PMF.fiberCond_apply, toPMF_map_snd_apply, Set.indicator_of_mem (by simp),
              Measure.toPMF_apply, hx]; exact ENNReal.mul_inv_cancel hy (measure_ne_top _ _)),
        pmfShannonEntropyReal_pure, mul_zero]
    · rfl

/-- **Deterministic vanishing of conditional Shannon entropy** of random variables. -/
theorem condEntropyRVReal_eq_zero_iff {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVReal U V P = 0 ↔ ∀ y : Y, P.map V {y} ≠ 0 →
      ∃ x : X, P.map (fun ω ↦ (U ω, V ω)) {(x, y)} = P.map V {y} := by
  have := Measure.isProbabilityMeasure_map (hU.prodMk hV)
  rw [condEntropyRVReal_def, condEntropyReal_eq_zero_iff, Measure.snd_map_prodMk₀ hU]

/-- Event-probability formulation of deterministic vanishing of conditional Shannon entropy. -/
theorem condEntropyRVReal_eq_zero_iff_measureReal {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVReal U V P = 0 ↔ ∀ y : Y, P.real (V ⁻¹' {y}) ≠ 0 →
      ∃ x : X, P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) = P.real (V ⁻¹' {y}) := by
  rw [condEntropyRVReal_eq_zero_iff hU hV]; refine forall_congr' fun y ↦ ?_
  have hVy := Measure.map_apply_of_aemeasurable hV (measurableSet_singleton y)
  rw [show (P.map V {y} ≠ 0) ↔ P.real (V ⁻¹' {y}) ≠ 0 from by
    rw [hVy, Measure.real]; exact not_congr ⟨fun h ↦ by simp [h],
      fun h ↦ ((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right (measure_ne_top P _)⟩]
  refine imp_congr_right fun _ ↦ exists_congr fun x ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hU.prodMk hV) (measurableSet_singleton (x, y)),
    ← Set.singleton_prod_singleton, Set.mk_preimage_prod, hVy, Measure.real, Measure.real,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P _)]

/-- Deterministic function of the conditioning variable has zero conditional entropy. -/
@[simp] theorem condEntropyRVReal_comp_self {g : Y → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hg : Measurable g) (hV : AEMeasurable V P) :
    condEntropyRVReal (g ∘ V) V P = 0 := by
  rw [condEntropyRVReal_eq_zero_iff (hg.comp_aemeasurable hV) hV]; intro y _; refine ⟨g y, ?_⟩
  rw [Measure.map_apply_of_aemeasurable ((hg.comp_aemeasurable hV).prodMk hV)
    (measurableSet_singleton _), Measure.map_apply_of_aemeasurable hV (measurableSet_singleton y)]
  congr 1; ext ω; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
    Prod.mk.injEq]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ rfl, h⟩⟩

/-- **Binary chain rule** conditioning on the second variable. -/
theorem shannonEntropyRVReal_prod_eq_right {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) P =
      shannonEntropyRVReal V P + condEntropyRVReal U V P := by
  have _ := hV -- not needed at this Mathlib pin
  rw [shannonEntropyRVReal_def, shannonEntropyReal_eq_snd_add_condEntropyReal,
    Measure.snd_map_prodMk₀ hU, ← shannonEntropyRVReal_def, ← condEntropyRVReal_def]

/-- **Binary chain rule** conditioning on the first variable. -/
theorem shannonEntropyRVReal_prod_eq_left {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) P =
      shannonEntropyRVReal U P + condEntropyRVReal V U P := by
  rw [← shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm (hU.prodMk hV),
    show (⇑MeasurableEquiv.prodComm ∘ fun ω ↦ (U ω, V ω)) = fun ω ↦ (V ω, U ω) from rfl,
    shannonEntropyRVReal_prod_eq_right hV hU]

/-- Conditional Shannon entropy of a constant random variable given `V` vanishes. -/
@[simp] theorem condEntropyRVReal_const_left (c : X) {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hV : AEMeasurable V P) :
    condEntropyRVReal (fun _ : Ω ↦ c) V P = 0 :=
  condEntropyRVReal_comp_self (g := fun _ : Y ↦ c) measurable_const hV

/-- Conditioning a random variable `U` on a constant leaves its Shannon entropy unchanged. -/
@[simp] theorem condEntropyRVReal_const_right {U : Ω → X} (c : Y) {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    condEntropyRVReal U (fun _ : Ω ↦ c) P = shannonEntropyRVReal U P := by
  linarith [shannonEntropyRVReal_prod_eq_right hU (aemeasurable_const (b := c)),
    shannonEntropyRVReal_prod_eq_left hU (aemeasurable_const (b := c)),
    shannonEntropyRVReal_const c P, condEntropyRVReal_const_left c hU]

/-- **Conditional chain rule** for a pair conditioned on $W$. -/
theorem condEntropyRVReal_prod_left {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyRVReal (fun ω ↦ (U ω, V ω)) W P =
      condEntropyRVReal V W P + condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P := by
  have hassoc : shannonEntropyRVReal (fun ω ↦ ((U ω, V ω), W ω)) P =
      shannonEntropyRVReal (fun ω ↦ (U ω, (V ω, W ω))) P :=
    (shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodAssoc ((hU.prodMk hV).prodMk hW)).symm
  linarith [shannonEntropyRVReal_prod_eq_right (hU.prodMk hV) hW,
    shannonEntropyRVReal_prod_eq_right hU (hV.prodMk hW), shannonEntropyRVReal_prod_eq_right hV hW]

/-- **$n$-variable additive chain rule** for discrete Shannon entropy. -/
theorem shannonEntropyRVReal_pi_fin {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)]
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ∀ k : Fin n, Ω → α k} (hU : ∀ k, AEMeasurable (U k) P) :
    shannonEntropyRVReal (fun ω (k : Fin n) ↦ U k ω) P = ∑ k : Fin n,
      condEntropyRVReal (U k) (fun ω (j : Fin k.val) ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ ω) P := by
  induction n with
  | zero =>
    have huniq : Unique (∀ k : Fin 0, α k) := inferInstance
    have : IsProbabilityMeasure (P.map fun ω (k : Fin 0) ↦ U k ω) :=
      Measure.isProbabilityMeasure_map (aemeasurable_pi_lambda _ hU)
    rw [Finset.univ_eq_empty, Finset.sum_empty, shannonEntropyRVReal_def, shannonEntropyReal_def,
      Finset.univ_unique, Finset.sum_singleton,
      show ({default} : Set (∀ k : Fin 0, α k)) = Set.univ by ext x; simp [Unique.eq_default x],
      probReal_univ, Real.negMulLog_one]
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), α k) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    rw [show shannonEntropyRVReal (fun ω (k : Fin (m + 1)) ↦ U k ω) P =
        shannonEntropyRVReal (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) P by
      rw [show (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) =
          e ∘ fun ω (k : Fin (m + 1)) ↦ U k ω by funext ω; ext1 <;> [rfl; (funext j; rfl)]]
      exact (shannonEntropyRVReal_comp_equiv e (aemeasurable_pi_lambda _ hU)).symm,
      shannonEntropyRVReal_prod_eq_right (hU (Fin.last m))
        (aemeasurable_pi_lambda _ fun j : Fin m ↦ hU j.castSucc),
      ih fun j ↦ hU j.castSucc, Fin.sum_univ_castSucc]; rfl
end ChainRuleAndNonnegativity
section FiberHelpers
variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z] [MeasurableSingletonClass Z]
private def fiberJointPMF [Fintype X] [Fintype Y] (μ : Measure ((X × Y) × Z))
    [IsProbabilityMeasure μ] (w : Z) (hw : μ.snd {w} ≠ 0) : PMF (X × Y) :=
  PMF.ofFintype (fun z ↦ μ {(z, w)} * (μ.snd {w})⁻¹) (by
    rw [← Finset.sum_mul, ← snd_apply_singleton_eq_sum μ w,
      ENNReal.mul_inv_cancel hw (measure_ne_top _ _)])

private lemma fiberJointPMF_real_apply [Fintype X] [Fintype Y] (μ : Measure ((X × Y) × Z))
    [IsProbabilityMeasure μ] (w : Z) (hw : μ.snd {w} ≠ 0) (z : X × Y) :
    (fiberJointPMF μ w hw).toMeasure.real {z} = μ.real {(z, w)} / μ.snd.real {w} := by
  rw [Measure.real, (fiberJointPMF μ w hw).toMeasure_apply_singleton _ (measurableSet_singleton _),
    fiberJointPMF, PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.real,
    Measure.real, div_eq_mul_inv]

private lemma sum_mul_log_div_eq_mul_sum_negMulLog {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (f : ι → ℝ) : (∑ i : ι, f i * Real.log (c / f i)) = c * ∑ i : ι, Real.negMulLog (f i / c) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hfi : f i = 0
  · simp [hfi]
  · rw [Real.negMulLog, Real.log_div hfi hc.ne', Real.log_div hc.ne' hfi]
    have := hc.ne'; field_simp; ring

private lemma map_prod_marginal [Fintype Y] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) (x : X) :
    (P.map U).real {x} = ∑ y : Y, P.real {ω | U ω = x ∧ V ω = y} := by
  rw [show P.map U = (P.map fun ω ↦ (V ω, U ω)).snd from (Measure.snd_map_prodMk₀ hV).symm,
    snd_real_singleton_eq_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real, Measure.map_apply_of_aemeasurable (hV.prodMk hU) (measurableSet_singleton _),
    Measure.real]; congr 2; ext ω; simp [and_comm]

private lemma triple_marginal_fst [Fintype Y] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (x : X) (w : Z) : (P.map fun ω ↦ (U ω, W ω)).real {(x, w)} =
      ∑ y : Y, (P.map fun ω ↦ ((U ω, V ω), W ω)).real {((x, y), w)} := by
  rw [map_prod_marginal (hU.prodMk hW) hV (x, w)]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  symm; rw [Measure.real, Measure.map_apply_of_aemeasurable ((hU.prodMk hV).prodMk hW)
    (measurableSet_singleton _), Measure.real]; congr 2; ext ω; simp [Prod.ext_iff, and_right_comm]

private lemma triple_marginal_snd [Fintype X] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (y : Y) (w : Z) : (P.map fun ω ↦ (V ω, W ω)).real {(y, w)} =
      ∑ x : X, (P.map fun ω ↦ ((U ω, V ω), W ω)).real {((x, y), w)} := by
  rw [map_prod_marginal (hV.prodMk hW) hU (y, w)]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  symm; rw [Measure.real, Measure.map_apply_of_aemeasurable ((hU.prodMk hV).prodMk hW)
    (measurableSet_singleton _), Measure.real]; congr 2; ext ω; simp [Prod.ext_iff]; tauto
end FiberHelpers
section MutualInformationAndSSA
variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype Z]
  [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]
/-- On finite singleton spaces, `mutualInfo ρ` is finite for any finite measure $\rho$. -/
theorem mutualInfo_ne_top_of_fintype {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsFiniteMeasure ρ] : mutualInfo ρ ≠ ∞ := by
  have hac : ρ ≪ ρ.fst.prod ρ.snd := Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ by
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun ⟨x, y⟩ hz ↦ ?_
    have hp := measure_mono_null
      (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hz)) h0
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, mul_eq_zero] at hp
    rcases hp with hf | hs
    · exact measure_mono_null (Set.singleton_subset_iff.2 (Set.mem_singleton x))
        ((Measure.fst_apply (measurableSet_singleton x)).symm.trans hf)
    · exact measure_mono_null (Set.singleton_subset_iff.2 (Set.mem_singleton y))
        ((Measure.snd_apply (measurableSet_singleton y)).symm.trans hs)
  rw [mutualInfo_def]; exact klDiv_ne_top hac Integrable.of_finite

/-- Measure mutual-information decomposition $(I(\rho))_{\mathbb{R}} =
H_{\mathbb{R}}(\rho_X) + H_{\mathbb{R}}(\rho_Y) - H_{\mathbb{R}}(\rho)$. -/
theorem toReal_mutualInfo_eq (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    (mutualInfo ρ).toReal =
      shannonEntropyReal ρ.fst + shannonEntropyReal ρ.snd - shannonEntropyReal ρ := by
  have hac := (klDiv_ne_top_iff.1 (mutualInfo_def ρ ▸ mutualInfo_ne_top_of_fintype ρ)).1
  rw [mutualInfo_def, toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype (f := llr ρ (ρ.fst.prod ρ.snd)) (μ := ρ) Integrable.of_finite]
  have hsum : (∑ z : X × Y, ρ.real {z} • llr ρ (ρ.fst.prod ρ.snd) z) =
      ∑ x : X, ∑ y : Y, (ρ.real {(x, y)} * (-Real.log (ρ.fst.real {x})) +
        ρ.real {(x, y)} * (-Real.log (ρ.snd.real {y})) - Real.negMulLog (ρ.real {(x, y)})) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [smul_eq_mul]
    by_cases hxy : ρ.real {(x, y)} = 0
    · simp [hxy]
    · have hxy_pos : 0 < ρ.real {(x, y)} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hxy)
      have hfst_pos : 0 < ρ.fst.real {x} := lt_of_lt_of_le hxy_pos <| by
        rw [fst_real_singleton_eq_sum ρ x]; exact Finset.single_le_sum
          (f := fun y' ↦ ρ.real {(x, y')}) (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ y)
      have hsnd_pos : 0 < ρ.snd.real {y} := lt_of_lt_of_le hxy_pos (singleton_le_snd_real ρ x y)
      have hprod_ne : (ρ.fst.prod ρ.snd) {(x, y)} ≠ 0 := fun h0 ↦ by
        have hp0 : (ρ.fst.prod ρ.snd).real {(x, y)} = 0 := by simp [Measure.real, h0]
        linarith [prod_real_singleton ρ.fst ρ.snd x y, mul_pos hfst_pos hsnd_pos]
      rw [Measure.llr_eq_log_real_div_real_singleton _ _ (x, y) hprod_ne (measure_ne_top _ _),
        prod_real_singleton, Real.log_div hxy (mul_pos hfst_pos hsnd_pos).ne',
        Real.log_mul hfst_pos.ne' hsnd_pos.ne', Real.negMulLog]; ring
  rw [hsum]; simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [show (∑ x : X, ∑ y : Y, ρ.real {(x, y)} * (-Real.log (ρ.fst.real {x}))) =
        shannonEntropyReal ρ.fst by
      rw [shannonEntropyReal_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_mul, ← fst_real_singleton_eq_sum ρ x, Real.negMulLog]; ring,
    show (∑ x : X, ∑ y : Y, ρ.real {(x, y)} * (-Real.log (ρ.snd.real {y}))) =
        shannonEntropyReal ρ.snd by
      rw [Finset.sum_comm, shannonEntropyReal_def]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_mul, ← snd_real_singleton_eq_sum ρ y, Real.negMulLog]; ring,
    show (∑ x : X, ∑ y : Y, Real.negMulLog (ρ.real {(x, y)})) = shannonEntropyReal ρ by
      rw [shannonEntropyReal_def, Fintype.sum_prod_type]]

/-- Mutual information $I_P(U; V)$ of random variables into finite singleton spaces is finite. -/
theorem mutualInfoRV_ne_top_of_fintype {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] : mutualInfoRV U V P ≠ ∞ := by
  rw [mutualInfoRV_def]; exact mutualInfo_ne_top_of_fintype _

/-- **Joint-entropy mutual information identity** for random variables. -/
theorem toReal_mutualInfoRV_eq_add_sub_joint {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    (mutualInfoRV U V P).toReal = shannonEntropyRVReal U P + shannonEntropyRVReal V P -
      shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) P := by
  have := Measure.isProbabilityMeasure_map (hU.prodMk hV)
  rw [mutualInfoRV_def, toReal_mutualInfo_eq, Measure.fst_map_prodMk₀ hV,
    Measure.snd_map_prodMk₀ hU, ← shannonEntropyRVReal_def, ← shannonEntropyRVReal_def,
    ← shannonEntropyRVReal_def]

/-- **Entropy-reduction mutual information identity** for random variables. -/
theorem toReal_mutualInfoRV_eq_sub_condEntropyRVReal {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    (mutualInfoRV U V P).toReal = shannonEntropyRVReal U P - condEntropyRVReal U V P := by
  rw [toReal_mutualInfoRV_eq_add_sub_joint hU hV, shannonEntropyRVReal_prod_eq_right hU hV]; ring

/-- **Conditioning reduces entropy**: $H_{P,\mathbb{R}}(U \mid V) \le H_{P,\mathbb{R}}(U)$. -/
theorem condEntropyRVReal_le_shannonEntropyRVReal {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVReal U V P ≤ shannonEntropyRVReal U P := by
  linarith [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV,
    ENNReal.toReal_nonneg (a := mutualInfoRV U V P)]

/-- Equality $H_{P,\mathbb{R}}(U \mid V) = H_{P,\mathbb{R}}(U)$ holds iff $U \perp_P V$. -/
theorem condEntropyRVReal_eq_shannonEntropyRVReal_iff {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVReal U V P = shannonEntropyRVReal U P ↔ U ⟂ᵢ[P] V := by
  rw [eq_comm, ← sub_eq_zero, ← toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV,
    ENNReal.toReal_eq_zero_iff, or_iff_left (mutualInfoRV_ne_top_of_fintype U V P),
    mutualInfoRV_eq_zero_iff_indepFun hU hV]

/-- **Subadditivity of joint Shannon entropy** of two random variables. -/
theorem shannonEntropyRVReal_prod_le_add {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) P ≤
      shannonEntropyRVReal U P + shannonEntropyRVReal V P := by
  linarith [toReal_mutualInfoRV_eq_add_sub_joint hU hV,
    ENNReal.toReal_nonneg (a := mutualInfoRV U V P)]

/-- Equality in subadditivity of joint Shannon entropy holds iff $U \perp_P V$. -/
theorem shannonEntropyRVReal_prod_eq_add_iff {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) P =
      shannonEntropyRVReal U P + shannonEntropyRVReal V P ↔ U ⟂ᵢ[P] V := by
  rw [shannonEntropyRVReal_prod_eq_right hU hV, add_comm (shannonEntropyRVReal U P),
    add_right_inj, condEntropyRVReal_eq_shannonEntropyRVReal_iff hU hV]

/-- **Four-entropy identity** for conditional mutual information. -/
theorem condMutualInfoRVReal_eq_joint {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal U V W P =
      shannonEntropyRVReal (fun ω ↦ (U ω, W ω)) P + shannonEntropyRVReal (fun ω ↦ (V ω, W ω)) P -
        shannonEntropyRVReal (fun ω ↦ ((U ω, V ω), W ω)) P - shannonEntropyRVReal W P := by
  rw [condMutualInfoRVReal_def]
  linarith [shannonEntropyRVReal_prod_eq_right hU hW, shannonEntropyRVReal_prod_eq_right hV hW,
    shannonEntropyRVReal_prod_eq_right (hU.prodMk hV) hW]

/-- **Entropy-drop identity** for conditional mutual information. -/
theorem condMutualInfoRVReal_eq_cond_sub {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal U V W P =
      condEntropyRVReal U W P - condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P := by
  rw [condMutualInfoRVReal_def, condEntropyRVReal_prod_left hU hV hW]; ring

/- Upstream this private lemma has `let μ := P.map fun ω ↦ ((U ω, V ω), W ω)` in its statement. At
this Mathlib pin the image measure has no `IsProbabilityMeasure` instance without a measurability
proof, so `μ` is a variable here and the two hypotheses on it are explicit. -/
private lemma condMutualInfoRVReal_eq_sum_fiber_of_eq {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (μ : Measure ((X × Y) × Z)) [IsProbabilityMeasure μ]
    (hμ : μ = P.map fun ω ↦ ((U ω, V ω), W ω)) :
    condMutualInfoRVReal U V W P = ∑ w : Z, if hw : μ.snd {w} ≠ 0 then
      μ.snd.real {w} * (mutualInfo (fiberJointPMF μ w hw).toMeasure).toReal else 0 := by
  rw [condMutualInfoRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def]
  change condEntropyReal (P.map fun ω ↦ (U ω, W ω)) +
      condEntropyReal (P.map fun ω ↦ (V ω, W ω)) -
        condEntropyReal (P.map fun ω ↦ ((U ω, V ω), W ω)) = _
  rw [← hμ]
  have hUW_snd : (P.map fun ω ↦ (U ω, W ω)).snd = μ.snd := by
    rw [hμ, Measure.snd_map_prodMk₀ hU, Measure.snd_map_prodMk₀ (hU.prodMk hV)]
  have hVW_snd : (P.map fun ω ↦ (V ω, W ω)).snd = μ.snd := by
    rw [hμ, Measure.snd_map_prodMk₀ hV, Measure.snd_map_prodMk₀ (hU.prodMk hV)]
  rw [condEntropyReal_def, condEntropyReal_def, condEntropyReal_def, hUW_snd, hVW_snd,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp_rw [triple_marginal_fst hU hV hW, triple_marginal_snd hU hV hW, ← hμ]
  by_cases hw : μ.snd {w} = 0
  · have hw_real : μ.snd.real {w} = 0 := by simp [Measure.real, hw]
    simp [hw, hw_real, singleton_eq_zero_of_snd_real hw_real]
  · rw [dif_pos hw]
    have hw_pos : 0 < μ.snd.real {w} := ENNReal.toReal_pos hw (measure_ne_top _ _)
    set q := (fiberJointPMF μ w hw).toMeasure with hq
    rw [toReal_mutualInfo_eq q, shannonEntropyReal_def, shannonEntropyReal_def,
      shannonEntropyReal_def]
    simp_rw [fst_real_singleton_eq_sum q, snd_real_singleton_eq_sum q, hq,
      fiberJointPMF_real_apply (μ := μ) w hw, ← Finset.sum_div]
    rw [sum_mul_log_div_eq_mul_sum_negMulLog hw_pos (fun x : X ↦ ∑ y : Y, μ.real {((x, y), w)}),
      sum_mul_log_div_eq_mul_sum_negMulLog hw_pos (fun y : Y ↦ ∑ x : X, μ.real {((x, y), w)}),
      sum_mul_log_div_eq_mul_sum_negMulLog hw_pos (fun z : X × Y ↦ μ.real {(z, w)})]; ring

/-- **Strong subadditivity of discrete Shannon entropy**: $0 \le I_{P,\mathbb{R}}(U; V \mid W)$. -/
theorem condMutualInfoRVReal_nonneg {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) : 0 ≤ condMutualInfoRVReal U V W P := by
  have := Measure.isProbabilityMeasure_map ((hU.prodMk hV).prodMk hW)
  rw [condMutualInfoRVReal_eq_sum_fiber_of_eq hU hV hW _ rfl]
  refine Finset.sum_nonneg fun w _ ↦ ?_
  split_ifs with hw <;> [exact mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg; exact le_rfl]

/-- Adding an observation cannot increase conditional entropy. -/
theorem condEntropyRVReal_prod_right_le {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P ≤ condEntropyRVReal U W P := by
  linarith [condMutualInfoRVReal_eq_cond_sub hU hV hW, condMutualInfoRVReal_nonneg hU hV hW]

/-- **Characterization of conditional independence** via vanishing conditional mutual info. -/
theorem condMutualInfoRVReal_eq_zero_iff {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) : condMutualInfoRVReal U V W P = 0 ↔ ∀ (x : X) (y : Y) (w : Z),
      P.real (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {w})) * P.real (W ⁻¹' {w}) =
        P.real (U ⁻¹' {x} ∩ W ⁻¹' {w}) * P.real (V ⁻¹' {y} ∩ W ⁻¹' {w}) := by
  set μ := P.map fun ω ↦ ((U ω, V ω), W ω)
  have hμ : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map ((hU.prodMk hV).prodMk hW)
  have hId : ∀ (x : X) (y : Y) (w : Z),
      (P.real (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {w})) * P.real (W ⁻¹' {w}) =
        P.real (U ⁻¹' {x} ∩ W ⁻¹' {w}) * P.real (V ⁻¹' {y} ∩ W ⁻¹' {w})) ↔
      μ.real {((x, y), w)} * μ.snd.real {w} =
        (∑ y' : Y, μ.real {((x, y'), w)}) * (∑ x' : X, μ.real {((x', y), w)}) := fun x y w ↦ by
    rw [show P.real (W ⁻¹' {w}) = μ.snd.real {w} by
        symm; rw [Measure.snd_map_prodMk₀ (hU.prodMk hV), Measure.real,
          Measure.map_apply_of_aemeasurable hW (measurableSet_singleton w), Measure.real],
      show P.real (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {w})) = μ.real {((x, y), w)} by
        symm; rw [Measure.real, Measure.map_apply_of_aemeasurable ((hU.prodMk hV).prodMk hW)
          (measurableSet_singleton _), show (fun ω ↦ ((U ω, V ω), W ω)) ⁻¹' {((x, y), w)} =
            U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {w}) by ext ω; simp [and_assoc], Measure.real],
      show P.real (U ⁻¹' {x} ∩ W ⁻¹' {w}) = ∑ y' : Y, μ.real {((x, y'), w)} by
        symm; rw [← triple_marginal_fst hU hV hW, Measure.real, Measure.map_apply_of_aemeasurable
          (hU.prodMk hW) (measurableSet_singleton _), ← Set.singleton_prod_singleton,
          Set.mk_preimage_prod, Measure.real],
      show P.real (V ⁻¹' {y} ∩ W ⁻¹' {w}) = ∑ x' : X, μ.real {((x', y), w)} by
        symm; rw [← triple_marginal_snd hU hV hW, Measure.real, Measure.map_apply_of_aemeasurable
          (hV.prodMk hW) (measurableSet_singleton _), ← Set.singleton_prod_singleton,
          Set.mk_preimage_prod, Measure.real]]
  have hqId : ∀ (w : Z) (hw : μ.snd {w} ≠ 0) (x : X) (y : Y),
      let q := (fiberJointPMF μ w hw).toMeasure
      q.real {(x, y)} = (q.fst.prod q.snd).real {(x, y)} ↔ μ.real {((x, y), w)} * μ.snd.real {w} =
        (∑ y' : Y, μ.real {((x, y'), w)}) * (∑ x' : X, μ.real {((x', y), w)}) :=
    fun w hw x y ↦ by
      have hw_ne : μ.snd.real {w} ≠ 0 := (ENNReal.toReal_pos hw (measure_ne_top _ _)).ne'
      dsimp only; rw [prod_real_singleton, fst_real_singleton_eq_sum, snd_real_singleton_eq_sum]
      simp_rw [fiberJointPMF_real_apply (μ := μ) w hw, ← Finset.sum_div]
      exact ⟨fun h ↦ by field_simp at h; linarith, fun h ↦ by field_simp; linarith⟩
  rw [condMutualInfoRVReal_eq_sum_fiber_of_eq hU hV hW μ rfl, Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ by
    split_ifs with hw <;> [exact mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg; exact le_rfl]]
  refine ⟨fun h x y w ↦ (hId x y w).2 ?_, fun h w _ ↦ ?_⟩
  · by_cases hw : μ.snd {w} = 0
    · have hw0 : μ.snd.real {w} = 0 := by simp [Measure.real, hw]
      simp [hw0, singleton_eq_zero_of_snd_real hw0]
    · have h0 := h w (Finset.mem_univ w); rw [dif_pos hw, mul_eq_zero] at h0
      have hw_ne := (ENNReal.toReal_pos hw (measure_ne_top _ _)).ne'
      have hmi0 := ((ENNReal.toReal_eq_zero_iff _).1 (h0.resolve_left hw_ne)).resolve_right
        (mutualInfo_ne_top_of_fintype _)
      exact (hqId w hw x y).1 (congrArg (fun m ↦ m.real {(x, y)}) (mutualInfo_eq_zero_iff.1 hmi0))
  · split_ifs with hw
    · set q := (fiberJointPMF μ w hw).toMeasure; set qp := q.fst.prod q.snd
      have hp_eq : q.toPMF = qp.toPMF := PMF.ext fun ⟨x, y⟩ ↦
        (ENNReal.toReal_eq_toReal_iff' (q.toPMF.apply_ne_top _) (qp.toPMF.apply_ne_top _)).1 <|
          (hqId w hw x y).2 ((hId x y w).1 (h x y w))
      have hq_eq : q = qp := by rw [← q.toPMF_toMeasure, hp_eq, qp.toPMF_toMeasure]
      rw [mutualInfo_eq_zero_iff.2 hq_eq, ENNReal.toReal_zero, mul_zero]
    · rfl

/-- **Conditional data-processing inequality** along any measurable map $h : Y \to Z$. -/
theorem condEntropyRVReal_le_comp_right {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {h : Y → Z} (hh : Measurable h) :
    condEntropyRVReal U V P ≤ condEntropyRVReal U (h ∘ V) P := by
  have heq : condEntropyRVReal U (fun ω ↦ (V ω, (h ∘ V) ω)) P = condEntropyRVReal U V P := by
    have hassoc : shannonEntropyRVReal (fun ω ↦ (U ω, (V ω, (h ∘ V) ω))) P =
        shannonEntropyRVReal (fun ω ↦ ((U ω, V ω), (h ∘ V) ω)) P := by
      change _ = shannonEntropyRVReal (MeasurableEquiv.prodAssoc.symm ∘
        fun ω ↦ (U ω, (V ω, (h ∘ V) ω))) P
      exact (shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodAssoc.symm
        (hU.prodMk (hV.prodMk (hh.comp_aemeasurable hV)))).symm
    have hdet : condEntropyRVReal (h ∘ V) (fun ω ↦ (U ω, V ω)) P = 0 := by
      change condEntropyRVReal ((h ∘ Prod.snd) ∘ fun ω ↦ (U ω, V ω)) (fun ω ↦ (U ω, V ω)) P = 0
      exact condEntropyRVReal_comp_self (hh.comp measurable_snd) (hU.prodMk hV)
    linarith [shannonEntropyRVReal_prod_eq_left hV (hh.comp_aemeasurable hV),
      condEntropyRVReal_comp_self hh hV, shannonEntropyRVReal_prod_eq_right hU hV,
      shannonEntropyRVReal_prod_eq_right hU (hV.prodMk (hh.comp_aemeasurable hV)),
      shannonEntropyRVReal_prod_eq_left (hU.prodMk hV) (hh.comp_aemeasurable hV)]
  rw [← heq]; exact condEntropyRVReal_prod_right_le hU hV (hh.comp_aemeasurable hV)
end MutualInformationAndSSA
section FanoHelpers
variable {X : Type*} [Fintype X]
private lemma pmfShannonEntropyReal_le_log_of_support_subset (p : PMF X) (s : Finset X)
    (hsub : p.support ⊆ (s : Set X)) : pmfShannonEntropyReal p ≤ Real.log (s.card : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have hne : Nonempty {x : X // x ∈ s} := ⟨⟨x₀, hsub hx₀⟩⟩
  let q : PMF {x : X // x ∈ s} := PMF.ofFintype (fun z ↦ p z.val) (by
    rw [← p.tsum_coe, tsum_fintype, Finset.sum_coe_sort s p]
    exact Finset.sum_subset (Finset.subset_univ s) fun x _ hxs ↦
      (p.apply_eq_zero_iff x).2 fun hxp ↦ hxs (hsub hxp))
  have hent_eq : pmfShannonEntropyReal p = pmfShannonEntropyReal q := by
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
      show (∑ z : {x : X // x ∈ s}, Real.negMulLog (q z).toReal) =
        ∑ x ∈ s, Real.negMulLog (p x).toReal from
        Finset.sum_coe_sort s fun x ↦ Real.negMulLog (p x).toReal]
    exact (Finset.sum_subset (Finset.subset_univ s) fun x _ hxs ↦ by
      simp [(p.apply_eq_zero_iff x).2 fun hxp ↦ hxs (hsub hxp)]).symm
  rw [hent_eq]; simpa [Fintype.card_coe] using pmfShannonEntropyReal_le_log_card q

private lemma pmfShannonEntropyReal_le_qaryEntropy (hcard : 2 ≤ Fintype.card X) (p : PMF X)
    (x₀ : X) :
    pmfShannonEntropyReal p ≤ Real.qaryEntropy (Fintype.card X) (1 - (p x₀).toReal) := by
  classical
  let e : X → Bool := fun x ↦ decide (x ≠ x₀)
  have hmap_false : p.map e false = p x₀ := by
    rw [PMF.map_apply, tsum_eq_single x₀]; · simp [e]
    · intro x hx; simp [e, hx]
  have hmap_true_real : (p.map e true).toReal = 1 - (p x₀).toReal := by
    have hsum : (p.map e true).toReal + (p.map e false).toReal = 1 := by
      simpa [Fintype.sum_bool] using (p.map e).sum_toReal_eq_one
    rw [hmap_false] at hsum; linarith
  have hbin : pmfShannonEntropyReal (p.map e) = Real.binEntropy (1 - (p x₀).toReal) := by
    have h := congrArg ENNReal.toReal (pmfShannonEntropy_bool (p.map e))
    have hnn := Real.binEntropy_nonneg ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top ((p.map e).coe_le_one true))
    rwa [toReal_pmfShannonEntropy, ENNReal.toReal_ofReal hnn, hmap_true_real] at h
  rw [pmfShannonEntropyReal_grouping p e, Fintype.sum_bool, hbin]
  have hfalse : (if hy : p.map e false ≠ 0 then
      (p.map e false).toReal * pmfShannonEntropyReal (p.fiberCond e false hy) else 0) = 0 := by
    split_ifs with hy
    · rw [pmf_eq_pure_of_apply_eq_one (x₀ := x₀) (((p.fiberCond e false hy).apply_eq_one_iff x₀).2
        (by ext x; rw [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage,
              Set.mem_singleton_iff, Set.mem_singleton_iff]
            exact ⟨fun ⟨hfx, _⟩ ↦ by simpa [e] using hfx,
              fun hx ↦ hx ▸ ⟨by simp [e], (p.mem_support_iff x₀).2 (hmap_false ▸ hy)⟩⟩)),
        pmfShannonEntropyReal_pure, mul_zero]
    · rfl
  have htrue : (if hy : p.map e true ≠ 0 then
      (p.map e true).toReal * pmfShannonEntropyReal (p.fiberCond e true hy) else 0) ≤
      (1 - (p x₀).toReal) * Real.log ((Fintype.card X : ℝ) - 1) := by
    have hcard_cast : ((Finset.univ.erase x₀ : Finset X).card : ℝ) = (Fintype.card X : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
        Nat.cast_sub (by omega), Nat.cast_one]
    split_ifs with hy
    · rw [hmap_true_real, ← hcard_cast]
      refine mul_le_mul_of_nonneg_left (pmfShannonEntropyReal_le_log_of_support_subset _
        (Finset.univ.erase x₀) fun x hx ↦ ?_) (hmap_true_real ▸ ENNReal.toReal_nonneg)
      rw [PMF.support_fiberCond] at hx
      exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨by simpa [e] using hx.1, Finset.mem_univ x⟩)
    · push Not at hy; simp [show 1 - (p x₀).toReal = 0 by rw [← hmap_true_real, hy]; simp]
  rw [hfalse, add_zero, qaryEntropy_eq]; linarith
end FanoHelpers
section FanoCore
variable {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X]
  [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
private lemma condEntropyReal_le_qaryEntropy_ne_diag (hcard : 2 ≤ Fintype.card X)
    (ρ : Measure (X × X)) [IsProbabilityMeasure ρ] :
    condEntropyReal ρ ≤ Real.qaryEntropy (Fintype.card X) (ρ.real {z : X × X | z.2 ≠ z.1}) := by
  classical
  have herr : ρ.real {z : X × X | z.2 ≠ z.1} = 1 - ∑ x : X, ρ.real {(x, x)} := by
    rw [measureReal_eq_sum_singleton, Fintype.sum_prod_type]
    have hrow : ∀ x : X,
        (∑ y : X, ({z : X × X | z.2 ≠ z.1} : Set (X × X)).indicator (fun a ↦ ρ.real {a}) (x, y)) =
          ρ.fst.real {x} - ρ.real {(x, x)} := fun x ↦ by
      rw [fst_real_singleton_eq_sum ρ x,
        ← Finset.add_sum_erase Finset.univ (fun y ↦ ρ.real {(x, y)}) (Finset.mem_univ x),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      simp only [Set.mem_ofPred_eq, ne_self_iff_false, not_false_eq_true, Set.indicator_of_notMem,
        zero_add, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun y hy ↦ Set.indicator_of_mem (Finset.ne_of_mem_erase hy) _
    simp_rw [hrow, Finset.sum_sub_distrib, sum_measureReal_singleton_eq_one ρ.fst]
  let ε : X → ℝ := fun y ↦ if ρ.snd {y} = 0 then 0 else 1 - ρ.real {(y, y)} / ρ.snd.real {y}
  have hε_mem : ∀ y : X, ε y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
    dsimp only [ε]; split_ifs with hy
    · exact ⟨le_rfl, zero_le_one⟩
    · have hy_pos : 0 < ρ.snd.real {y} := ENNReal.toReal_pos hy (measure_ne_top _ _)
      exact ⟨sub_nonneg.2 ((div_le_one hy_pos).2 (singleton_le_snd_real ρ y y)),
        sub_le_self _ (div_nonneg measureReal_nonneg hy_pos.le)⟩
  have havg : ∑ y : X, ρ.snd.real {y} * ε y = ρ.real {z : X × X | z.2 ≠ z.1} := by
    have hterm : ∀ y : X, ρ.snd.real {y} * ε y = ρ.snd.real {y} - ρ.real {(y, y)} := fun y ↦ by
      dsimp only [ε]; split_ifs with hy
      · have hy0 : ρ.snd.real {y} = 0 := by simp [Measure.real, hy]
        simp [hy0, singleton_eq_zero_of_snd_real hy0]
      · have hne : ρ.snd.real {y} ≠ 0 := (ENNReal.toReal_pos hy (measure_ne_top _ _)).ne'
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hne]
    simp_rw [hterm, Finset.sum_sub_distrib, sum_measureReal_singleton_eq_one ρ.snd, herr]
  have hstep1 : condEntropyReal ρ ≤
      ∑ y : X, ρ.snd.real {y} * Real.qaryEntropy (Fintype.card X) (ε y) := by
    rw [condEntropyReal_eq_sum_fiberCond]; refine Finset.sum_le_sum fun y _ ↦ ?_
    split_ifs with hy
    · have hy_snd : ρ.snd {y} ≠ 0 := by rwa [← toPMF_map_snd_apply]
      let qX : PMF X := (ρ.toPMF.fiberCond Prod.snd y hy).map Prod.fst
      have hent_eq : pmfShannonEntropyReal (ρ.toPMF.fiberCond Prod.snd y hy) =
          pmfShannonEntropyReal qX :=
        ((pmfShannonEntropyReal_map_eq_iff _ _).2 fun ⟨x₁, y₁⟩ hx₁ ⟨x₂, y₂⟩ hx₂ h12 ↦ by
          rw [PMF.support_fiberCond] at hx₁ hx₂; exact Prod.ext h12 (hx₁.1.trans hx₂.1.symm)).symm
      have hqX : qX y = ρ {(y, y)} * (ρ.snd {y})⁻¹ := by
        rw [PMF.map_apply, tsum_eq_single (y, y)]
        · rw [if_pos rfl, PMF.fiberCond_apply, toPMF_map_snd_apply,
            Set.indicator_of_mem (by simp), Measure.toPMF_apply]
        · rintro ⟨x', y'⟩ hne; by_cases hx' : y = x'
          · subst hx'; simp [PMF.fiberCond_apply, Set.mem_preimage, Set.mem_singleton_iff,
              show y' ≠ y from fun h ↦ hne (Prod.ext rfl h)]
          · simp [hx']
      rw [toPMF_map_snd_apply, ← Measure.real, hent_eq, show ε y = 1 - (qX y).toReal by
        simp [ε, hy_snd, hqX, ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.real, div_eq_mul_inv]]
      exact mul_le_mul_of_nonneg_left (pmfShannonEntropyReal_le_qaryEntropy hcard qX y)
        measureReal_nonneg
    · push Not at hy
      simp [show ρ.snd.real {y} = 0 by rw [Measure.real, ← toPMF_map_snd_apply, hy]; simp]
  have hjensen := Real.strictConcaveOn_qaryEntropy (q := Fintype.card X).concaveOn.le_map_sum
    (t := Finset.univ) (w := fun y : X ↦ ρ.snd.real {y}) (p := ε)
    (fun y _ ↦ measureReal_nonneg) (sum_measureReal_singleton_eq_one ρ.snd) (fun y _ ↦ hε_mem y)
  simp only [smul_eq_mul, havg] at hjensen; exact hstep1.trans hjensen

/-- **Post-processed $q$-ary Fano inequality** for estimator $\hat{g} : Y \to X$. -/
theorem condEntropyRVReal_comp_le_qaryEntropy (hcard : 2 ≤ Fintype.card X) {U : Ω → X}
    {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) {gHat : Y → X} (hg : Measurable gHat) :
    condEntropyRVReal U (gHat ∘ V) P ≤
      Real.qaryEntropy (Fintype.card X) (P.real {ω | gHat (V ω) ≠ U ω}) := by
  rw [condEntropyRVReal_def, show P.real {ω | gHat (V ω) ≠ U ω} =
      (P.map fun ω ↦ (U ω, (gHat ∘ V) ω)).real {z : X × X | z.2 ≠ z.1} by
    rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable
      (hU.prodMk (hg.comp_aemeasurable hV)) MeasurableSet.of_discrete]; rfl]
  have := Measure.isProbabilityMeasure_map (hU.prodMk (hg.comp_aemeasurable hV))
  exact condEntropyReal_le_qaryEntropy_ne_diag hcard _
end FanoCore
section FanoInequality
variable {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
/-- **Fano's $q$-ary estimation error inequality** for $2 \le |X|$. -/
theorem condEntropyRVReal_le_qaryEntropy (hcard : 2 ≤ Fintype.card X) {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {gHat : Y → X} (hg : Measurable gHat) : condEntropyRVReal U V P ≤
      Real.qaryEntropy (Fintype.card X) (P.real {ω | gHat (V ω) ≠ U ω}) :=
  (condEntropyRVReal_le_comp_right hU hV hg).trans
    (condEntropyRVReal_comp_le_qaryEntropy hcard hU hV hg)

/-- Expanded form of Fano's inequality in terms of `Real.binEntropy` and $\log(|X| - 1)$. -/
theorem condEntropyRVReal_le_binEntropy_add_mul_log (hcard : 2 ≤ Fintype.card X) {U : Ω → X}
    {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) {gHat : Y → X} (hg : Measurable gHat) :
    condEntropyRVReal U V P ≤ Real.binEntropy (P.real {ω | gHat (V ω) ≠ U ω}) +
      P.real {ω | gHat (V ω) ≠ U ω} * Real.log ((Fintype.card X : ℝ) - 1) := by
  refine (condEntropyRVReal_le_qaryEntropy hcard hU hV hg).trans_eq ?_
  rw [qaryEntropy_eq, add_comm]

/-- Binary Fano inequality ($|X| = 2$): $H_{P,\mathbb{R}}(U \mid V) \le h_{\mathrm{bin}}(p_e)$. -/
theorem condEntropyRVReal_le_binEntropy_of_card_two (hcard : Fintype.card X = 2) {U : Ω → X}
    {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) {gHat : Y → X} (hg : Measurable gHat) :
    condEntropyRVReal U V P ≤ Real.binEntropy (P.real {ω | gHat (V ω) ≠ U ω}) := by
  simpa [hcard] using condEntropyRVReal_le_qaryEntropy (by omega) hU hV hg

/-- **Affine Fano error bound**: $H_{P,\mathbb{R}}(U \mid V) - \log 2 \le p_e \log(|X| - 1)$. -/
theorem condEntropyRVReal_sub_log_two_le_mul_error (hcard : 2 ≤ Fintype.card X) {U : Ω → X}
    {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) {gHat : Y → X} (hg : Measurable gHat) :
    condEntropyRVReal U V P - Real.log 2 ≤
      P.real {ω | gHat (V ω) ≠ U ω} * Real.log ((Fintype.card X : ℝ) - 1) := by
  linarith [condEntropyRVReal_le_binEntropy_add_mul_log hcard hU hV hg,
    Real.binEntropy_le_log_two (p := P.real {ω | gHat (V ω) ≠ U ω})]

/-- **Explicit probability-of-error lower bound** for $|X| \ge 3$. -/
theorem div_log_card_sub_one_le_error (hcard : 3 ≤ Fintype.card X) {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {gHat : Y → X} (hg : Measurable gHat) :
    (condEntropyRVReal U V P - Real.log 2) / Real.log ((Fintype.card X : ℝ) - 1) ≤
      P.real {ω | gHat (V ω) ≠ U ω} := by
  have hc : (3 : ℝ) ≤ Fintype.card X := by exact_mod_cast hcard
  rw [div_le_iff₀ (Real.log_pos (by linarith))]
  exact condEntropyRVReal_sub_log_two_le_mul_error (by omega) hU hV hg

/-- **Uniform-prior mutual-information Fano bound** for $U$ uniformly distributed on $X$. -/
theorem log_card_sub_toReal_mutualInfoRV_le_qaryEntropy {β : Type*} [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (hcard : 2 ≤ Fintype.card X) {U : Ω → X}
    {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hunif : ∀ x : X, (P.map U) {x} = (Fintype.card X : ℝ≥0∞)⁻¹)
    {gHat : β → X} (hg : Measurable gHat) :
    Real.log (Fintype.card X) - (mutualInfoRV U V P).toReal ≤
      Real.qaryEntropy (Fintype.card X) (P.real {ω | gHat (V ω) ≠ U ω}) := by
  let _ : Fintype β := Fintype.ofFinite β
  have := Measure.isProbabilityMeasure_map hU
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV, shannonEntropyRVReal_def,
    (shannonEntropyReal_eq_log_card_iff (P.map U)).2 hunif, sub_sub_cancel]
  exact condEntropyRVReal_le_qaryEntropy hcard hU hV hg
end FanoInequality
section Witnesses
/-- On `Bool`, independent variables have zero `condMutualInfoRVReal`, whereas independent coins
conditioned on their XOR parity have strictly positive `condMutualInfoRVReal`. -/
theorem exists_bool_condMutualInfoRVReal_zero_and_pos :
    (∃ (P : Measure (Bool × Bool)) (U V W : Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable U ∧ Measurable V ∧ Measurable W ∧
        condMutualInfoRVReal U V W P = 0) ∧
    (∃ (P : Measure (Bool × Bool)) (U V W : Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable U ∧ Measurable V ∧ Measurable W ∧
        0 < condMutualInfoRVReal U V W P) := by
  let P₀ : Measure (Bool × Bool) :=
    (PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure
  let W₂ : Bool × Bool → Bool := fun z ↦ bne z.1 z.2
  have hW₂ : Measurable W₂ := Measurable.of_discrete
  refine ⟨⟨P₀, Prod.fst, Prod.snd, fun _ ↦ false, inferInstance, measurable_fst, measurable_snd,
      measurable_const, ?_⟩,
    ⟨P₀, Prod.fst, Prod.snd, W₂, inferInstance, measurable_fst, measurable_snd, hW₂, ?_⟩⟩
  · rw [condMutualInfoRVReal_def, condEntropyRVReal_const_right false measurable_fst.aemeasurable,
      condEntropyRVReal_const_right false measurable_snd.aemeasurable,
      condEntropyRVReal_const_right false (measurable_fst.prodMk measurable_snd).aemeasurable]
    rw [(shannonEntropyRVReal_prod_eq_add_iff measurable_fst.aemeasurable
      measurable_snd.aemeasurable).2 ((indepFun_iff_map_prod_eq_prod_map_map
        measurable_fst.aemeasurable measurable_snd.aemeasurable).2 (by
          rw [show P₀.map (fun z : Bool × Bool ↦ (z.1, z.2)) = P₀ from Measure.map_id,
            ← Measure.fst, ← Measure.snd, Measure.fst_prod, Measure.snd_prod]))]
    ring
  · refine lt_of_le_of_ne (condMutualInfoRVReal_nonneg measurable_fst.aemeasurable
      measurable_snd.aemeasurable hW₂.aemeasurable) (Ne.symm fun h0 ↦ ?_)
    have hspec := (condMutualInfoRVReal_eq_zero_iff measurable_fst.aemeasurable
      measurable_snd.aemeasurable hW₂.aemeasurable).1 h0 true true false
    have hsing : ∀ z : Bool × Bool, P₀.real {z} = 4⁻¹ := fun ⟨a, b⟩ ↦ by
      rw [prod_real_singleton, Measure.real, Measure.real,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_bool]; norm_num
    rw [measureReal_eq_sum_singleton, measureReal_eq_sum_singleton,
      measureReal_eq_sum_singleton, measureReal_eq_sum_singleton] at hspec
    simp [Fintype.sum_prod_type, hsing, W₂] at hspec

/-- Sharp attainment witness for Fano's $3$-ary inequality on `Fin 3` at $p_e = 1/2 \in (0, 1)$. -/
theorem exists_fin_three_fano_eq :
    ∃ (P : Measure (Fin 3 × Fin 3)) (U V : Fin 3 × Fin 3 → Fin 3) (gHat : Fin 3 → Fin 3),
      IsProbabilityMeasure P ∧ Measurable U ∧ Measurable V ∧ Measurable gHat ∧
        0 < P.real {ω | gHat (V ω) ≠ U ω} ∧ P.real {ω | gHat (V ω) ≠ U ω} < 1 ∧
        condEntropyRVReal U V P =
          Real.qaryEntropy (Fintype.card (Fin 3)) (P.real {ω | gHat (V ω) ≠ U ω}) := by
  have hne : ((0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2) ∧ ((1 : Fin 3) ≠ 0 ∧ (1 : Fin 3) ≠ 2) ∧
      ((2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1) := by decide
  let w : Fin 3 × Fin 3 → ℝ := fun z ↦ if z.1 = z.2 then 6⁻¹ else 12⁻¹
  have hw_nn : ∀ z, 0 ≤ w z := fun z ↦ by dsimp [w]; split_ifs <;> positivity
  have hw_sum : ∑ z : Fin 3 × Fin 3, ENNReal.ofReal (w z) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hw_nn z, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, w, ↓reduceIte, hne]; norm_num
  let P : Measure (Fin 3 × Fin 3) := (PMF.ofFintype (fun z ↦ ENNReal.ofReal (w z)) hw_sum).toMeasure
  use P, Prod.fst, Prod.snd, id, inferInstance, measurable_fst, measurable_snd, measurable_id
  have hsing : ∀ i j : Fin 3, P.real {(i, j)} = if i = j then (6 : ℝ)⁻¹ else (12 : ℝ)⁻¹ := fun i j ↦
    by rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
         PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn (i, j))]
  have hsnd : ∀ j : Fin 3, P.snd.real {j} = (3 : ℝ)⁻¹ := fun j ↦ by
    fin_cases j <;> simp [snd_real_singleton_eq_sum, Fin.sum_univ_three, hsing] <;> norm_num
  have herr : P.real {ω : Fin 3 × Fin 3 | id (ω.2) ≠ ω.1} = 2⁻¹ := by
    rw [measureReal_eq_sum_singleton, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Set.indicator_apply, Set.mem_ofPred_eq, id_eq, hsing, ne_eq,
      hne, not_false_eq_true, not_true_eq_false, ↓reduceIte]; norm_num
  refine ⟨by rw [herr]; norm_num, by rw [herr]; norm_num, ?_⟩
  rw [condEntropyRVReal_def, show P.map (fun ω : Fin 3 × Fin 3 ↦ (ω.1, ω.2)) = P from
    Measure.map_id, condEntropyReal_def, herr, Fintype.card_fin, qaryEntropy_eq]
  simp only [Fin.sum_univ_three, hsnd, hsing, hne, ↓reduceIte, Real.binEntropy_two_inv]
  rw [show ((3 : ℝ)⁻¹ / (6 : ℝ)⁻¹) = 2 by norm_num, show ((3 : ℝ)⁻¹ / (12 : ℝ)⁻¹) = 4 by norm_num,
    show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring,
    show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num]; ring
end Witnesses
end InformationTheory
end

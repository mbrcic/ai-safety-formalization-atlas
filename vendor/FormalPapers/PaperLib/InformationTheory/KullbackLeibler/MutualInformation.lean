module

public import Mathlib.Probability.Independence.Basic
public import PaperLib.Compat.KullbackLeibler

/-!
# Mutual Information, Multi-Information, Erasure Tensorization, and Han's Inequality

This module develops mutual information on binary product measurable spaces, multi-information
(total correlation) on finite indexed product spaces, coordinate-erasure tensorization of relative
entropy, and Han's leave-one-out inequalities for relative entropy and multi-information. Using
`MeasureTheory.Measure.fitLaw` and the Pythagorean projection identity
`TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw` along coordinate projections, every decomposition,
variational characterization, data-processing bound, and tensorization inequality holds on arbitrary
measurable spaces without topological or standard-Borel disintegration hypotheses.

## Main declarations

* `InformationTheory.mutualInfo`, `InformationTheory.mutualInfoRV`: mutual information
  $I(\rho) = D(\rho \Vert \rho_1 \otimes \rho_2)$ of a joint measure on $\alpha \times \beta$ and
  mutual information $I_P(X; Y)$ of two random variables under $P$.
* `InformationTheory.mutualInfo_prod`, `InformationTheory.mutualInfo_eq_zero_iff`,
  `InformationTheory.mutualInfo_swap`, `InformationTheory.mutualInfoRV_comm`,
  `InformationTheory.mutualInfoRV_eq_zero_iff_indepFun`: vanishing on product laws, Gibbs
  characterization of independence (`ProbabilityTheory.IndepFun`), and coordinate-swap symmetry.
* `InformationTheory.fitLaw_fst_prod`, `InformationTheory.fitLaw_snd_prod`,
  `InformationTheory.klDiv_prod_eq_mutualInfo_add`: marginal projections of product measures and the
  exact binary product decomposition
  $D(\rho \Vert \nu_1 \otimes \nu_2) = I(\rho) + D(\rho_1 \Vert \nu_1) + D(\rho_2 \Vert \nu_2)$.
* `InformationTheory.klDiv_fst_prod_eq_mutualInfo_add`,
  `InformationTheory.klDiv_prod_snd_eq_mutualInfo_add`,
  `InformationTheory.mutualInfo_le_klDiv_fst_prod`, `InformationTheory.mutualInfo_eq_iInf_klDiv`,
  `InformationTheory.klDiv_fst_prod_eq_mutualInfo_iff`: golden formula (variational center of
  gravity) and unique attainment at the true marginal when $I(\rho) < \infty$.
* `InformationTheory.mutualInfo_map_prodMap_le`, `InformationTheory.mutualInfoRV_comp_le`:
  two-sided data processing inequalities under product measurable maps.
* `InformationTheory.multiInfo`, `InformationTheory.multiInfo_pi`,
  `InformationTheory.multiInfo_eq_zero_iff`,
  `InformationTheory.multiInfo_map_eq_zero_iff_iIndepFun`: multi-information
  $I_{\mathrm{tot}}(\mu) = D(\mu \Vert \bigotimes_i (\mathrm{ev}_i)_\# \mu)$ and characterization of
  mutual independence (`ProbabilityTheory.iIndepFun`).
* `InformationTheory.klDiv_pi_eq_multiInfo_add_sum`, `InformationTheory.sum_klDiv_eval_le_klDiv_pi`,
  `InformationTheory.sum_klDiv_eval_eq_klDiv_pi_iff`: exact $n$-fold coordinate product
  decomposition and marginal sum lower bound with equality characterization.
* `InformationTheory.map_removeNth_pi`,
  `InformationTheory.klDiv_pi_eq_klDiv_removeNth_add_klDiv_fitLaw`,
  `InformationTheory.klDiv_pi_le_sum_klDiv_fitLaw_removeNth`,
  `InformationTheory.sum_klDiv_removeNth_le_mul_klDiv_pi`,
  `InformationTheory.sum_multiInfo_removeNth_le_mul_multiInfo`: leave-one-out Pythagorean identity,
  coordinate-erasure tensorization of relative entropy, and Han's inequalities for relative entropy
  and multi-information.
* `InformationTheory.uniformBoolMeasure`, `InformationTheory.diagonalBoolMeasure`,
  `InformationTheory.mutualInfo_diagonalBoolMeasure`,
  `InformationTheory.exists_mutualInfo_pos_and_zero`,
  `InformationTheory.multiInfo_diagonalTripleBoolMeasure`,
  `InformationTheory.exists_multiInfo_pos_and_zero`: domain-authentic non-vacuity witnesses on
  `Bool × Bool` and `Fin 3 → Bool`.

## References

* Pouya Agheli, Mohammad Javad Emadi, Hamzeh Beyranvand, *Designing Cost- and Energy-Efficient
  Cell-Free Massive MIMO Network with Fiber and FSO Fronthaul Links*, arXiv:2011.08511 (2020)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

section MutualInfo

variable {α β γ δ Ω : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
  [MeasurableSpace Ω]

/-- The **mutual information** of a joint measure $\rho$ on $\alpha \times \beta$, defined as the
relative entropy $D(\rho \Vert \rho_1 \otimes \rho_2)$ against the product of its first and second
marginals. -/
noncomputable def mutualInfo (ρ : Measure (α × β)) : ℝ≥0∞ :=
  klDiv ρ (ρ.fst.prod ρ.snd)

/-- Definitional unfolding of `mutualInfo` as `klDiv ρ (ρ.fst.prod ρ.snd)`. -/
theorem mutualInfo_def (ρ : Measure (α × β)) :
    mutualInfo ρ = klDiv ρ (ρ.fst.prod ρ.snd) :=
  (rfl)

/-- The **mutual information of two random variables** $X : \Omega \to \alpha$ and
$Y : \Omega \to \beta$ under a measure $P$ on $\Omega$, defined as the mutual information of their
joint pushforward law. -/
noncomputable def mutualInfoRV (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ≥0∞ :=
  mutualInfo (P.map fun ω ↦ (X ω, Y ω))

/-- Definitional unfolding of `mutualInfoRV` as `mutualInfo` of the joint pushforward law
`P.map fun ω ↦ (X ω, Y ω)`. -/
theorem mutualInfoRV_def (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    mutualInfoRV X Y P = mutualInfo (P.map fun ω ↦ (X ω, Y ω)) :=
  (rfl)

/-- The mutual information of the zero measure on `α × β` is zero. -/
@[simp, grind =]
theorem mutualInfo_zero : mutualInfo (0 : Measure (α × β)) = 0 := by
  simp [mutualInfo]

/-- The mutual information of an independent product of two probability measures vanishes. -/
@[simp, grind =]
theorem mutualInfo_prod (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : mutualInfo (μ.prod ν) = 0 := by
  simp [mutualInfo]

/-- For a probability measure $\rho$ on $\alpha \times \beta$, the mutual information vanishes if
and only if $\rho$ equals the product of its marginals. -/
@[simp, grind =]
theorem mutualInfo_eq_zero_iff {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] :
    mutualInfo ρ = 0 ↔ ρ = ρ.fst.prod ρ.snd := by
  rw [mutualInfo_def, klDiv_eq_zero_iff]

/- At this Mathlib pin the image of a probability measure is known to be a probability measure only
for an almost everywhere measurable map; the lemmas below cover the maps used here. -/

private lemma isProbabilityMeasure_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (e : X ≃ᵐ Y) : IsProbabilityMeasure (μ.map e) :=
  Measure.isProbabilityMeasure_map e.measurable.aemeasurable

private lemma isProbabilityMeasure_map_eval {ι : Type*} {A : ι → Type*}
    [∀ i, MeasurableSpace (A i)] (μ : Measure (Π i, A i)) [IsProbabilityMeasure μ] (i : ι) :
    IsProbabilityMeasure (μ.map (Function.eval i)) :=
  Measure.isProbabilityMeasure_map (measurable_pi_apply i).aemeasurable

private lemma isProbabilityMeasure_map_removeNth {n : ℕ} {A : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (A i)] (μ : Measure (Π i, A i)) [IsProbabilityMeasure μ]
    (i : Fin (n + 1)) : IsProbabilityMeasure (μ.map (Fin.removeNth i)) :=
  Measure.isProbabilityMeasure_map
    (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _).aemeasurable

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Mutual information is invariant under swapping the two coordinates of a probability measure. -/
theorem mutualInfo_swap (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    mutualInfo (ρ.map Prod.swap) = mutualInfo ρ := by
  rw [mutualInfo_def, mutualInfo_def, Measure.fst_map_swap, Measure.snd_map_swap,
    ← Measure.prod_swap]
  exact klDiv_map_measurableEquiv ρ (ρ.fst.prod ρ.snd) MeasurableEquiv.prodComm

/-- Mutual information of two almost-everywhere measurable random variables is symmetric. -/
theorem mutualInfoRV_comm {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P = mutualInfoRV Y X P := by
  have hswap : (P.map fun ω ↦ (Y ω, X ω)) = (P.map fun ω ↦ (X ω, Y ω)).map Prod.swap := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hX.prodMk hY)]
    rfl
  have := Measure.isProbabilityMeasure_map (hX.prodMk hY)
  rw [mutualInfoRV_def, mutualInfoRV_def, hswap, mutualInfo_swap]

/-- Two almost-everywhere measurable random variables under a probability measure $P$ are
independent if and only if their mutual information vanishes. -/
theorem mutualInfoRV_eq_zero_iff_indepFun {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P = 0 ↔ X ⟂ᵢ[P] Y := by
  have := Measure.isProbabilityMeasure_map (hX.prodMk hY)
  rw [mutualInfoRV_def, mutualInfo_eq_zero_iff, Measure.fst_map_prodMk₀ hY,
    Measure.snd_map_prodMk₀ hX, ← indepFun_iff_map_prod_eq_prod_map_map hX hY]

/-- Reweighting a product measure $\nu_1 \otimes \nu_2$ along the first projection toward an
absolutely continuous finite law $\mu_1 \ll \nu_1$ replaces the first factor by $\mu_1$. -/
theorem fitLaw_fst_prod {μ₁ ν₁ : Measure α} (ν₂ : Measure β) [IsFiniteMeasure μ₁]
    [IsFiniteMeasure ν₁] [IsProbabilityMeasure ν₂] (hμ₁ : μ₁ ≪ ν₁) :
    (ν₁.prod ν₂).fitLaw Prod.fst μ₁ = μ₁.prod ν₂ := by
  have hmap : (ν₁.prod ν₂).map Prod.fst = ν₁ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.fitLaw_def, hmap, withDensity_apply _ (hs.prod ht),
    ← Measure.prod_restrict s t,
    lintegral_prod (fun z : α × β ↦ μ₁.rnDeriv ν₁ z.1) (by fun_prop)]
  simp_rw [lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const _ ((Measure.measurable_rnDeriv μ₁ ν₁).mono le_rfl le_rfl),
    ← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq μ₁ ν₁ hμ₁]

/-- Reweighting a product measure $\nu_1 \otimes \nu_2$ along the second projection toward an
absolutely continuous finite law $\mu_2 \ll \nu_2$ replaces the second factor by $\mu_2$. -/
theorem fitLaw_snd_prod (ν₁ : Measure α) {μ₂ ν₂ : Measure β} [IsProbabilityMeasure ν₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂] (hμ₂ : μ₂ ≪ ν₂) :
    (ν₁.prod ν₂).fitLaw Prod.snd μ₂ = ν₁.prod μ₂ := by
  have hmap : (ν₁.prod ν₂).map Prod.snd = ν₂ := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.fitLaw_def, hmap, withDensity_apply _ (hs.prod ht),
    ← Measure.prod_restrict s t,
    lintegral_prod (fun z : α × β ↦ μ₂.rnDeriv ν₂ z.2) (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ,
    ← withDensity_apply _ ht, Measure.withDensity_rnDeriv_eq μ₂ ν₂ hμ₂]
  rw [mul_comm]

/-- **Exact product decomposition of relative entropy**: for any probability measure $\rho$ on
$\alpha \times \beta$ and probability measures $\nu_1$ on $\alpha$ and $\nu_2$ on $\beta$,
$D(\rho \Vert \nu_1 \otimes \nu_2) = I(\rho) + D(\rho_1 \Vert \nu_1) + D(\rho_2 \Vert \nu_2)$. -/
theorem klDiv_prod_eq_mutualInfo_add (ρ : Measure (α × β)) (ν₁ : Measure α) (ν₂ : Measure β)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    klDiv ρ (ν₁.prod ν₂) = mutualInfo ρ + klDiv ρ.fst ν₁ + klDiv ρ.snd ν₂ := by
  have hfst : (ν₁.prod ν₂).map Prod.fst = ν₁ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw measurable_fst rfl, hfst]
  change klDiv ρ.fst ν₁ + klDiv ρ ((ν₁.prod ν₂).fitLaw Prod.fst ρ.fst) = _
  by_cases h₁ : ρ.fst ≪ ν₁
  · rw [fitLaw_fst_prod ν₂ h₁]
    have hsnd : (ρ.fst.prod ν₂).map Prod.snd = ν₂ := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    rw [TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw measurable_snd rfl, hsnd]
    change klDiv ρ.fst ν₁ + (klDiv ρ.snd ν₂ + klDiv ρ ((ρ.fst.prod ν₂).fitLaw Prod.snd ρ.snd)) = _
    by_cases h₂ : ρ.snd ≪ ν₂
    · rw [fitLaw_snd_prod ρ.fst h₂, ← mutualInfo_def]
      abel
    · simp [klDiv_of_not_ac h₂]
  · simp [klDiv_of_not_ac h₁]

/-- **Golden formula (marginal-projection identity)** for mutual information: for any probability
measure $\rho$ on $\alpha \times \beta$ and any probability measure $\nu_2$ on $\beta$,
$D(\rho \Vert \rho_1 \otimes \nu_2) = I(\rho) + D(\rho_2 \Vert \nu_2)$. -/
theorem klDiv_fst_prod_eq_mutualInfo_add (ρ : Measure (α × β)) (ν₂ : Measure β)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν₂] :
    klDiv ρ (ρ.fst.prod ν₂) = mutualInfo ρ + klDiv ρ.snd ν₂ := by
  rw [klDiv_prod_eq_mutualInfo_add, klDiv_self, add_zero]

/-- Symmetric golden formula fixing the second marginal:
$D(\rho \Vert \nu_1 \otimes \rho_2) = I(\rho) + D(\rho_1 \Vert \nu_1)$. -/
theorem klDiv_prod_snd_eq_mutualInfo_add (ρ : Measure (α × β)) (ν₁ : Measure α)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν₁] :
    klDiv ρ (ν₁.prod ρ.snd) = mutualInfo ρ + klDiv ρ.fst ν₁ := by
  rw [klDiv_prod_eq_mutualInfo_add, klDiv_self, add_zero]

/-- Mutual information never exceeds the relative entropy of $\rho$ against $\rho_1 \otimes \nu_2$
for any probability measure $\nu_2$. -/
theorem mutualInfo_le_klDiv_fst_prod (ρ : Measure (α × β)) (ν₂ : Measure β)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν₂] :
    mutualInfo ρ ≤ klDiv ρ (ρ.fst.prod ν₂) := by
  rw [klDiv_fst_prod_eq_mutualInfo_add]
  exact le_self_add

/-- **Variational center-of-gravity representation** of mutual information:
$I(\rho) = \inf_{\nu_2} D(\rho \Vert \rho_1 \otimes \nu_2)$ over all probability measures $\nu_2$
on $\beta$. -/
theorem mutualInfo_eq_iInf_klDiv (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ = ⨅ (ν₂ : Measure β) (_ : IsProbabilityMeasure ν₂), klDiv ρ (ρ.fst.prod ν₂) := by
  refine le_antisymm (le_iInf₂ fun ν₂ _ ↦ mutualInfo_le_klDiv_fst_prod ρ ν₂) ?_
  refine iInf₂_le_of_le ρ.snd inferInstance ?_
  rw [mutualInfo_def]

/-- When $I(\rho) < \infty$, the second marginal $\rho_2$ is the unique probability measure $\nu_2$
attaining $D(\rho \Vert \rho_1 \otimes \nu_2) = I(\rho)$. -/
theorem klDiv_fst_prod_eq_mutualInfo_iff {ρ : Measure (α × β)} {ν₂ : Measure β}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν₂] (hfin : mutualInfo ρ ≠ ∞) :
    klDiv ρ (ρ.fst.prod ν₂) = mutualInfo ρ ↔ ν₂ = ρ.snd := by
  rw [klDiv_fst_prod_eq_mutualInfo_add]
  nth_rw 2 [← add_zero (mutualInfo ρ)]
  rw [ENNReal.add_right_inj hfin, klDiv_eq_zero_iff, eq_comm]

/-- **Two-sided data processing inequality** for mutual information: pushing a probability measure
$\rho$ on $\alpha \times \beta$ forward along a product of measurable maps $f \times g$ cannot
increase mutual information. -/
theorem mutualInfo_map_prodMap_le (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    mutualInfo (ρ.map (Prod.map f g)) ≤ mutualInfo ρ := by
  have hfst : (ρ.map (Prod.map f g)).fst = ρ.fst.map f := by
    rw [Measure.fst, Measure.map_map measurable_fst (hf.prodMap hg),
      show Prod.fst ∘ Prod.map f g = f ∘ Prod.fst from rfl, ← Measure.map_map hf measurable_fst,
      ← Measure.fst]
  have hsnd : (ρ.map (Prod.map f g)).snd = ρ.snd.map g := by
    rw [Measure.snd, Measure.map_map measurable_snd (hf.prodMap hg),
      show Prod.snd ∘ Prod.map f g = g ∘ Prod.snd from rfl, ← Measure.map_map hg measurable_snd,
      ← Measure.snd]
  rw [mutualInfo_def, mutualInfo_def, hfst, hsnd, Measure.map_prod_map _ _ hf hg]
  exact klDiv_map_le ρ (ρ.fst.prod ρ.snd) (hf.prodMap hg)

/-- **Two-sided data processing inequality** for random-variable mutual information. -/
theorem mutualInfoRV_comp_le {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : α → γ} {g : β → δ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hf : Measurable f) (hg : Measurable g) :
    mutualInfoRV (f ∘ X) (g ∘ Y) P ≤ mutualInfoRV X Y P := by
  have hmap : (P.map fun ω ↦ (f (X ω), g (Y ω))) =
      (P.map fun ω ↦ (X ω, Y ω)).map (Prod.map f g) := by
    rw [AEMeasurable.map_map_of_aemeasurable (hf.prodMap hg).aemeasurable (hX.prodMk hY)]
    rfl
  rw [mutualInfoRV_def, mutualInfoRV_def]
  change mutualInfo (P.map fun ω ↦ (f (X ω), g (Y ω))) ≤ _
  rw [hmap]
  have := Measure.isProbabilityMeasure_map (hX.prodMk hY)
  exact mutualInfo_map_prodMap_le _ hf hg

end MutualInfo

section MultiInfo

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- The **multi-information** (or **total correlation**) of a measure $\mu$ on
$\prod_{i \in \iota} \alpha_i$, defined as the relative entropy
$D(\mu \Vert \bigotimes_{i \in \iota} (\mathrm{ev}_i)_\# \mu)$ against the product of its
coordinate marginals. -/
noncomputable def multiInfo (μ : Measure (Π i : ι, α i)) : ℝ≥0∞ :=
  klDiv μ (Measure.pi fun i ↦ μ.map (Function.eval i))

/-- Definitional unfolding of `multiInfo` as relative entropy against the product of coordinate
marginals `Measure.pi fun i ↦ μ.map (Function.eval i)`. -/
theorem multiInfo_def (μ : Measure (Π i : ι, α i)) :
    multiInfo μ = klDiv μ (Measure.pi fun i ↦ μ.map (Function.eval i)) :=
  (rfl)

/-- The multi-information of a product of probability measures vanishes. -/
@[simp, grind =]
theorem multiInfo_pi (ν : Π i : ι, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)] :
    multiInfo (Measure.pi ν) = 0 := by
  have hmarg : (fun i ↦ (Measure.pi ν).map (Function.eval i)) = ν :=
    funext fun i ↦ (measurePreserving_eval ν i).map_eq
  rw [multiInfo_def, hmarg, klDiv_self]

/-- For a probability measure $\mu$ on $\prod_{i \in \iota} \alpha_i$, the multi-information
vanishes if and only if $\mu$ equals the product of its coordinate marginals. -/
@[simp, grind =]
theorem multiInfo_eq_zero_iff {μ : Measure (Π i : ι, α i)} [IsProbabilityMeasure μ] :
    multiInfo μ = 0 ↔ μ = Measure.pi fun i ↦ μ.map (Function.eval i) := by
  rw [multiInfo_def, klDiv_eq_zero_iff]

/-- A finite family of almost-everywhere measurable random variables $(X_i)_{i \in \iota}$ under a
probability measure $P$ is mutually independent if and only if the multi-information of its joint
law vanishes. -/
theorem multiInfo_map_eq_zero_iff_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Π i : ι, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) :
    multiInfo (P.map fun ω i ↦ X i ω) = 0 ↔ iIndepFun X P := by
  have hmarg : ∀ i, (P.map fun ω j ↦ X j ω).map (Function.eval i) = P.map (X i) := fun i ↦ by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
      (aemeasurable_pi_lambda _ hX)]
    rfl
  have : IsProbabilityMeasure (P.map fun ω i ↦ X i ω) :=
    Measure.isProbabilityMeasure_map (aemeasurable_pi_lambda _ hX)
  rw [multiInfo_eq_zero_iff]
  simp_rw [hmarg]
  exact (iIndepFun_iff_map_fun_eq_pi_map hX).symm

end MultiInfo

section MultiInfoDecomposition

private lemma eq_of_subsingleton_prob {X : Type*} [MeasurableSpace X] [Subsingleton X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s _
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]

private lemma klDiv_pi_eq_multiInfo_add_sum_fin :
    ∀ (n : ℕ) {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
      (μ : Measure (Π i : Fin n, α i)) [IsProbabilityMeasure μ]
      (ν : Π i : Fin n, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)],
      klDiv μ (Measure.pi ν) =
        multiInfo μ + ∑ i : Fin n, klDiv (μ.map (Function.eval i)) (ν i)
  | 0, α, _, μ, _, ν, _ => by
    rw [eq_of_subsingleton_prob μ (Measure.pi ν), klDiv_self, multiInfo_pi,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  | n + 1, α, _, μ, _, ν, hν => by
    let e := MeasurableEquiv.piFinSuccAbove α 0
    let ρ := μ.map e
    have hρ : IsProbabilityMeasure ρ := isProbabilityMeasure_map_equiv μ e
    have hμ_eval := isProbabilityMeasure_map_eval μ
    have hρ_eval := isProbabilityMeasure_map_eval ρ.snd
    let ν' : Π j : Fin n, Measure (α (Fin.succAbove 0 j)) := fun j ↦ ν (Fin.succAbove 0 j)
    have hν' : ∀ j : Fin n, IsProbabilityMeasure (ν' j) := fun j ↦ hν (Fin.succAbove 0 j)
    have hfst_ρ : ρ.fst = μ.map (Function.eval 0) := by
      rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
      rfl
    have hsnd_eval : ∀ j : Fin n,
        ρ.snd.map (Function.eval j) = μ.map (Function.eval (Fin.succAbove 0 j)) := fun j ↦ by
      rw [Measure.snd, Measure.map_map (measurable_pi_apply j) measurable_snd,
        Measure.map_map ((measurable_pi_apply j).comp measurable_snd) e.measurable]
      rfl
    have hpi_ν : (Measure.pi ν).map e = (ν 0).prod (Measure.pi ν') :=
      (measurePreserving_piFinSuccAbove ν 0).map_eq
    have hpi_μ : (Measure.pi fun i ↦ μ.map (Function.eval i)).map e =
        ρ.fst.prod (Measure.pi fun j : Fin n ↦ ρ.snd.map (Function.eval j)) := by
      rw [(measurePreserving_piFinSuccAbove (fun i ↦ μ.map (Function.eval i)) 0).map_eq, hfst_ρ]
      congr 2
      funext j
      exact (hsnd_eval j).symm
    have hkl_ν : klDiv μ (Measure.pi ν) =
        mutualInfo ρ + klDiv (μ.map (Function.eval 0)) (ν 0) +
          klDiv ρ.snd (Measure.pi ν') := by
      rw [← klDiv_map_measurableEquiv μ (Measure.pi ν) e, hpi_ν,
        klDiv_prod_eq_mutualInfo_add ρ (ν 0) (Measure.pi ν'), hfst_ρ]
    have hkl_μ : multiInfo μ = mutualInfo ρ + multiInfo ρ.snd := by
      rw [multiInfo_def, ← klDiv_map_measurableEquiv μ _ e, hpi_μ,
        klDiv_fst_prod_eq_mutualInfo_add, ← multiInfo_def]
    rw [hkl_ν, klDiv_pi_eq_multiInfo_add_sum_fin n ρ.snd ν',
      Fin.sum_univ_succAbove _ 0, hkl_μ]
    simp_rw [hsnd_eval, ν']
    abel

/-- **Exact $n$-fold product decomposition of relative entropy**: for any probability measure $\mu$
on a finite product $\prod_{i \in \iota} \alpha_i$ and any family of coordinate probability measures
$(\nu_i)_{i \in \iota}$,
$D(\mu \Vert \bigotimes_{i \in \iota} \nu_i) = I_{\mathrm{tot}}(\mu) + \sum_{i \in \iota}
D((\mathrm{ev}_i)_\# \mu \Vert \nu_i)$. -/
theorem klDiv_pi_eq_multiInfo_add_sum {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : Measure (Π i : ι, α i)) [IsProbabilityMeasure μ]
    (ν : Π i : ι, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv μ (Measure.pi ν) =
      multiInfo μ + ∑ i : ι, klDiv (μ.map (Function.eval i)) (ν i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ : (Π k : Fin (Fintype.card ι), α (e k)) ≃ᵐ Π i : ι, α i :=
    MeasurableEquiv.piCongrLeft α e
  let μ' : Measure (Π k : Fin (Fintype.card ι), α (e k)) := μ.map φ.symm
  have hμ' : IsProbabilityMeasure μ' := isProbabilityMeasure_map_equiv μ φ.symm
  have hμ : μ'.map φ = μ := MeasurableEquiv.map_map_symm φ
  have hν : (Measure.pi fun k ↦ ν (e k)).map φ = Measure.pi ν :=
    Measure.pi_map_piCongrLeft e ν
  have heval : ∀ k : Fin (Fintype.card ι),
      μ'.map (Function.eval k) = μ.map (Function.eval (e k)) := fun k ↦ by
    rw [← hμ, Measure.map_map (measurable_pi_apply (e k)) φ.measurable]
    congr 1
    funext x
    exact (MeasurableEquiv.piCongrLeft_apply_apply e x k).symm
  have hmi : multiInfo μ' = multiInfo μ := by
    have hpi : (Measure.pi fun k ↦ μ'.map (Function.eval k)).map φ =
        Measure.pi fun i ↦ μ.map (Function.eval i) := by
      simp_rw [heval]
      exact Measure.pi_map_piCongrLeft e (fun i ↦ μ.map (Function.eval i))
    rw [multiInfo_def, multiInfo_def, ← klDiv_map_measurableEquiv μ' _ φ, hpi, hμ]
  calc klDiv μ (Measure.pi ν)
      = klDiv (μ'.map φ) ((Measure.pi fun k ↦ ν (e k)).map φ) := by rw [hμ, hν]
    _ = klDiv μ' (Measure.pi fun k ↦ ν (e k)) := klDiv_map_measurableEquiv _ _ φ
    _ = multiInfo μ' +
          ∑ k : Fin (Fintype.card ι), klDiv (μ'.map (Function.eval k)) (ν (e k)) :=
        klDiv_pi_eq_multiInfo_add_sum_fin (Fintype.card ι) μ' (fun k ↦ ν (e k))
    _ = multiInfo μ +
          ∑ k : Fin (Fintype.card ι), klDiv (μ.map (Function.eval (e k))) (ν (e k)) := by
        rw [hmi]
        simp_rw [heval]
    _ = multiInfo μ + ∑ i : ι, klDiv (μ.map (Function.eval i)) (ν i) := by
        rw [e.sum_comp (fun i ↦ klDiv (μ.map (Function.eval i)) (ν i))]

/-- **Marginal sum lower bound**: the sum of coordinate marginal relative entropies never exceeds
the joint relative entropy against a product measure. -/
theorem sum_klDiv_eval_le_klDiv_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : Measure (Π i : ι, α i)) [IsProbabilityMeasure μ]
    (ν : Π i : ι, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)] :
    ∑ i : ι, klDiv (μ.map (Function.eval i)) (ν i) ≤ klDiv μ (Measure.pi ν) := by
  rw [klDiv_pi_eq_multiInfo_add_sum]
  exact le_add_self

/-- When $D(\mu \Vert \bigotimes_{i \in \iota} \nu_i) < \infty$, the sum of coordinate marginal
relative entropies equals the joint relative entropy if and only if $\mu$ is the product of its
marginals. -/
theorem sum_klDiv_eval_eq_klDiv_pi_iff {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : Measure (Π i : ι, α i)} [IsProbabilityMeasure μ]
    {ν : Π i : ι, Measure (α i)} [∀ i, IsProbabilityMeasure (ν i)]
    (hfin : klDiv μ (Measure.pi ν) ≠ ∞) :
    ∑ i : ι, klDiv (μ.map (Function.eval i)) (ν i) = klDiv μ (Measure.pi ν) ↔
      μ = Measure.pi fun i ↦ μ.map (Function.eval i) := by
  have hsum_ne_top : ∑ i : ι, klDiv (μ.map (Function.eval i)) (ν i) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (sum_klDiv_eval_le_klDiv_pi μ ν)
  rw [klDiv_pi_eq_multiInfo_add_sum, add_comm]
  nth_rw 1 [← add_zero (∑ i : ι, klDiv (μ.map (Function.eval i)) (ν i))]
  rw [ENNReal.add_right_inj hsum_ne_top, eq_comm, multiInfo_eq_zero_iff]

end MultiInfoDecomposition

section ErasureTensorizationAndHan

private lemma measurable_removeNth {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (α k)] (i : Fin (n + 1)) :
    Measurable (Fin.removeNth (α := α) i) :=
  measurable_snd.comp (MeasurableEquiv.piFinSuccAbove α i).measurable

/-- Pushing a finite product measure $\bigotimes_{k = 0}^n \nu_k$ forward along the coordinate
erasure map `Fin.removeNth i` yields the product of the remaining $n$ coordinate measures. -/
@[simp, grind =]
theorem map_removeNth_pi {n : ℕ} {α : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (α k)]
    (ν : Π k : Fin (n + 1), Measure (α k)) [∀ k, IsProbabilityMeasure (ν k)]
    (i : Fin (n + 1)) :
    (Measure.pi ν).map (Fin.removeNth i) = Measure.pi (fun j : Fin n ↦ ν (i.succAbove j)) := by
  have hcomp : Fin.removeNth (α := α) i = Prod.snd ∘ MeasurableEquiv.piFinSuccAbove α i := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (MeasurableEquiv.piFinSuccAbove α i).measurable,
    (measurePreserving_piFinSuccAbove ν i).map_eq, Measure.map_snd_prod, measure_univ, one_smul]

/-- **Leave-one-out Pythagorean identity**: decomposing relative entropy against a product measure
along the coordinate erasure map `Fin.removeNth i`. -/
theorem klDiv_pi_eq_klDiv_removeNth_add_klDiv_fitLaw {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (α k)] (μ : Measure (Π k : Fin (n + 1), α k)) [IsProbabilityMeasure μ]
    (ν : Π k : Fin (n + 1), Measure (α k)) [∀ k, IsProbabilityMeasure (ν k)]
    (i : Fin (n + 1)) :
    klDiv μ (Measure.pi ν) =
      klDiv (μ.map (Fin.removeNth i)) (Measure.pi (fun j : Fin n ↦ ν (i.succAbove j))) +
        klDiv μ ((Measure.pi ν).fitLaw (Fin.removeNth i) (μ.map (Fin.removeNth i))) := by
  have h := TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw (π := Measure.pi ν) (σ := μ)
    (measurable_removeNth i) rfl
  rwa [map_removeNth_pi] at h

private lemma fitLaw_removeNth_pi_map_piFinSuccAbove {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (α k)] {μ : Measure (Π k : Fin (n + 1), α k)} [IsProbabilityMeasure μ]
    (ν : Π k : Fin (n + 1), Measure (α k)) [∀ k, IsProbabilityMeasure (ν k)]
    (i : Fin (n + 1))
    (hac : μ.map (Fin.removeNth i) ≪ Measure.pi (fun j : Fin n ↦ ν (i.succAbove j))) :
    ((Measure.pi ν).fitLaw (Fin.removeNth i) (μ.map (Fin.removeNth i))).map
        (MeasurableEquiv.piFinSuccAbove α i) =
      (ν i).prod (μ.map (Fin.removeNth i)) := by
  let e := MeasurableEquiv.piFinSuccAbove α i
  rw [Measure.fitLaw_def, map_removeNth_pi, e.map_withDensity,
    (measurePreserving_piFinSuccAbove ν i).map_eq]
  have hfun : (fun y : α i × (Π j : Fin n, α (i.succAbove j)) ↦
      (μ.map (Fin.removeNth i)).rnDeriv (Measure.pi fun j ↦ ν (i.succAbove j))
        (Fin.removeNth i (e.symm y))) =
      fun y ↦ (μ.map (Fin.removeNth i)).rnDeriv (Measure.pi fun j ↦ ν (i.succAbove j)) y.2 := by
    funext y
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  rw [hfun]
  have hfit := fitLaw_snd_prod (ν i) (μ₂ := μ.map (Fin.removeNth i))
    (ν₂ := Measure.pi fun j ↦ ν (i.succAbove j)) hac
  rw [Measure.fitLaw_def, Measure.map_snd_prod, measure_univ, one_smul] at hfit
  exact hfit

private lemma map_coordCast {ι : Type*} {x y : ι} (A : ι → Type*)
    [∀ i, MeasurableSpace (A i)] (ν : Π i, Measure (A i)) (h : x = y) :
    (ν x).map (MeasurableEquiv.cast (congrArg A h) (by subst h; rfl)) = ν y := by
  subst h
  ext s _
  rw [MeasurableEquiv.map_apply]
  rfl

private lemma apply_eq_cast_apply {ι : Type*} {x y : ι} (A : ι → Type*)
    (f : Π i, A i) (h : x = y) :
    f y = cast (congrArg A h) (f x) := by
  subst h
  rfl

private lemma map_removeNth_fitLaw_removeNth_pi {n : ℕ} {α : Fin (n + 2) → Type*}
    [∀ k, MeasurableSpace (α k)] {μ : Measure (Π k : Fin (n + 2), α k)} [IsProbabilityMeasure μ]
    (ν : Π k : Fin (n + 2), Measure (α k)) [∀ k, IsProbabilityMeasure (ν k)]
    (j : Fin (n + 1))
    (hac : μ.map (Fin.removeNth j.castSucc) ≪
      Measure.pi (fun k : Fin (n + 1) ↦ ν (j.castSucc.succAbove k))) :
    ((Measure.pi ν).fitLaw (Fin.removeNth j.castSucc)
        (μ.map (Fin.removeNth j.castSucc))).map (Fin.removeNth (Fin.last (n + 1))) =
      (Measure.pi (fun k : Fin (n + 1) ↦ ν ((Fin.last (n + 1)).succAbove k))).fitLaw
        (Fin.removeNth j)
        ((μ.map (Fin.removeNth (Fin.last (n + 1)))).map (Fin.removeNth j)) := by
  let L : Fin (n + 2) := Fin.last (n + 1)
  let j' : Fin (n + 2) := j.castSucc
  have hj'_eq : j' = L.succAbove j := by simp [L, j']
  let νL : Π k : Fin (n + 1), Measure (α (L.succAbove k)) := fun k ↦ ν (L.succAbove k)
  let μL : Measure (Π k : Fin (n + 1), α (L.succAbove k)) := μ.map (Fin.removeNth L)
  have hμL : IsProbabilityMeasure μL := isProbabilityMeasure_map_removeNth μ L
  have h_idx : ∀ k : Fin n,
      j'.succAbove ((Fin.last n).succAbove k) = L.succAbove (j.succAbove k) := by
    intro k
    have h1 := Fin.succAbove_succAbove_succAbove_predAbove L j k
    have hp : j.predAbove L = Fin.last n := Fin.predAbove_right_last
    rw [hp, ← hj'_eq] at h1
    exact h1
  let castCoord : ∀ k : Fin n,
      α (j'.succAbove ((Fin.last n).succAbove k)) ≃ᵐ α (L.succAbove (j.succAbove k)) :=
    fun k ↦ MeasurableEquiv.cast (congrArg α (h_idx k)) (by rw [h_idx k])
  let E_tail : (Π k : Fin n, α (j'.succAbove ((Fin.last n).succAbove k))) ≃ᵐ
      (Π k : Fin n, α (L.succAbove (j.succAbove k))) :=
    MeasurableEquiv.piCongrRight castCoord
  let castHead : α j' ≃ᵐ α (L.succAbove j) :=
    MeasurableEquiv.cast (congrArg α hj'_eq) (by rw [← hj'_eq])
  let e_top := MeasurableEquiv.piFinSuccAbove α j'
  let e_bot := MeasurableEquiv.piFinSuccAbove (fun k : Fin (n + 1) ↦ α (L.succAbove k)) j
  let rem_n : (Π k : Fin (n + 1), α (j'.succAbove k)) →
      Π k : Fin n, α (j'.succAbove ((Fin.last n).succAbove k)) :=
    Fin.removeNth (Fin.last n)
  have hrem_n : Measurable rem_n :=
    measurable_removeNth (α := fun k : Fin (n + 1) ↦ α (j'.succAbove k)) (Fin.last n)
  have hfactor : (e_bot ∘ Fin.removeNth (α := α) L) =
      Prod.map castHead (E_tail ∘ rem_n) ∘ e_top := by
    funext x
    ext
    · simp only [Function.comp_apply, e_bot, e_top, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply, Prod.map_fst]
      exact apply_eq_cast_apply α x hj'_eq
    · rename_i k
      simp only [Function.comp_apply, e_bot, e_top, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply, Prod.map_snd, E_tail, rem_n]
      change x (L.succAbove (j.succAbove k)) =
        castCoord k (x (j'.succAbove ((Fin.last n).succAbove k)))
      exact apply_eq_cast_apply α x (h_idx k)
  have hmap_μ : μL.map (Fin.removeNth j) =
      ((μ.map (Fin.removeNth j')).map rem_n).map E_tail := by
    rw [Measure.map_map E_tail.measurable hrem_n,
      Measure.map_map (E_tail.measurable.comp hrem_n) (measurable_removeNth j'),
      Measure.map_map (measurable_removeNth j) (measurable_removeNth L)]
    congr 1
    funext x
    have hf := congrArg Prod.snd (congrFun hfactor x)
    simpa [e_bot, e_top] using hf
  have hmap_ν : Measure.pi (fun k : Fin n ↦ νL (j.succAbove k)) =
      ((Measure.pi fun k : Fin (n + 1) ↦ ν (j'.succAbove k)).map rem_n).map E_tail := by
    have h1 : (Measure.pi fun k : Fin (n + 1) ↦ ν (j'.succAbove k)).map rem_n =
        Measure.pi (fun k : Fin n ↦ ν (j'.succAbove ((Fin.last n).succAbove k))) :=
      map_removeNth_pi (fun k : Fin (n + 1) ↦ ν (j'.succAbove k)) (Fin.last n)
    have hE_eq : (E_tail : (Π k : Fin n, α (j'.succAbove ((Fin.last n).succAbove k))) →
        Π k : Fin n, α (L.succAbove (j.succAbove k))) =
        fun x k ↦ castCoord k (x k) := rfl
    rw [h1, hE_eq, Measure.pi_map_pi fun k ↦ (castCoord k).measurable.aemeasurable]
    congr 1
    funext k
    exact (map_coordCast α ν (h_idx k)).symm
  have hac_bot : μL.map (Fin.removeNth j) ≪ Measure.pi (fun k : Fin n ↦ νL (j.succAbove k)) := by
    rw [hmap_μ, hmap_ν]
    exact (hac.map hrem_n).map E_tail.measurable
  refine MeasurableEquiv.map_measurableEquiv_injective e_bot ?_
  rw [fitLaw_removeNth_pi_map_piFinSuccAbove νL j hac_bot,
    Measure.map_map e_bot.measurable (measurable_removeNth L), hfactor,
    ← Measure.map_map (castHead.measurable.prodMap (E_tail.measurable.comp hrem_n))
      e_top.measurable,
    fitLaw_removeNth_pi_map_piFinSuccAbove ν j' hac,
    ← Measure.map_prod_map _ _ castHead.measurable (E_tail.measurable.comp hrem_n),
    map_coordCast α ν hj'_eq, ← Measure.map_map E_tail.measurable hrem_n, ← hmap_μ]

/-- **Coordinate-erasure tensorization of relative entropy**: for any probability measure $\mu$ on
$\prod_{k = 0}^n \alpha_k$ and any product of coordinate probability measures
$\nu = \bigotimes_{k = 0}^n \nu_k$, the relative entropy $D(\mu \Vert \nu)$ is bounded by the sum
of the leave-one-out projection divergences. -/
theorem klDiv_pi_le_sum_klDiv_fitLaw_removeNth :
    ∀ {n : ℕ} {α : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (α k)]
      (μ : Measure (Π k : Fin (n + 1), α k)) [IsProbabilityMeasure μ]
      (ν : Π k : Fin (n + 1), Measure (α k)) [∀ k, IsProbabilityMeasure (ν k)],
      klDiv μ (Measure.pi ν) ≤
        ∑ i : Fin (n + 1),
          klDiv μ ((Measure.pi ν).fitLaw (Fin.removeNth i) (μ.map (Fin.removeNth i)))
  | 0, α, _, μ, _, ν, hν => by
    have hν₀ : ∀ j : Fin 0, IsProbabilityMeasure (ν ((0 : Fin 1).succAbove j)) :=
      fun j ↦ hν ((0 : Fin 1).succAbove j)
    have := isProbabilityMeasure_map_removeNth μ 0
    rw [Fin.sum_univ_one, klDiv_pi_eq_klDiv_removeNth_add_klDiv_fitLaw μ ν 0,
      eq_of_subsingleton_prob (μ.map (Fin.removeNth 0))
        (Measure.pi fun j : Fin 0 ↦ ν ((0 : Fin 1).succAbove j)),
      klDiv_self, zero_add]
  | n + 1, α, _, μ, _, ν, hν => by
    by_cases htop :
        ∑ i : Fin (n + 2),
          klDiv μ ((Measure.pi ν).fitLaw (Fin.removeNth i) (μ.map (Fin.removeNth i))) = ∞
    · rw [htop]
      exact le_top
    have hterm_ne_top : ∀ i : Fin (n + 2),
        klDiv μ ((Measure.pi ν).fitLaw (Fin.removeNth i) (μ.map (Fin.removeNth i))) ≠ ∞ :=
      fun i h ↦ htop (ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ i, h⟩)
    have hac_rem : ∀ j : Fin (n + 1),
        μ.map (Fin.removeNth j.castSucc) ≪
          Measure.pi (fun k : Fin (n + 1) ↦ ν (j.castSucc.succAbove k)) := by
      intro j
      have hμ_ac : μ ≪ (Measure.pi ν).fitLaw (Fin.removeNth j.castSucc)
          (μ.map (Fin.removeNth j.castSucc)) := by
        have := Measure.isFiniteMeasure_fitLaw (π := Measure.pi ν)
          (μ := μ.map (Fin.removeNth j.castSucc)) (measurable_removeNth j.castSucc)
        exact (klDiv_ne_top_iff.1 (hterm_ne_top j.castSucc)).1
      have hμ_pi : μ ≪ Measure.pi ν := hμ_ac.trans Measure.fitLaw_absolutelyContinuous
      rw [← map_removeNth_pi ν j.castSucc]
      exact hμ_pi.map (measurable_removeNth j.castSucc)
    let L : Fin (n + 2) := Fin.last (n + 1)
    let μL := μ.map (Fin.removeNth L)
    have hμL : IsProbabilityMeasure μL := isProbabilityMeasure_map_removeNth μ L
    let νL : Π k : Fin (n + 1), Measure (α (L.succAbove k)) := fun k ↦ ν (L.succAbove k)
    have hνL : ∀ k : Fin (n + 1), IsProbabilityMeasure (νL k) := fun k ↦ hν (L.succAbove k)
    have hdpi : ∀ j : Fin (n + 1),
        klDiv μL ((Measure.pi νL).fitLaw (Fin.removeNth j) (μL.map (Fin.removeNth j))) ≤
          klDiv μ ((Measure.pi ν).fitLaw (Fin.removeNth j.castSucc)
            (μ.map (Fin.removeNth j.castSucc))) := by
      intro j
      have := Measure.isFiniteMeasure_fitLaw (π := Measure.pi ν)
        (μ := μ.map (Fin.removeNth j.castSucc)) (measurable_removeNth j.castSucc)
      rw [← map_removeNth_fitLaw_removeNth_pi ν j (hac_rem j)]
      exact klDiv_map_le μ _ (measurable_removeNth L)
    calc klDiv μ (Measure.pi ν)
        = klDiv μL (Measure.pi νL) +
            klDiv μ ((Measure.pi ν).fitLaw (Fin.removeNth L) (μ.map (Fin.removeNth L))) :=
          klDiv_pi_eq_klDiv_removeNth_add_klDiv_fitLaw μ ν L
      _ ≤ (∑ j : Fin (n + 1),
            klDiv μL ((Measure.pi νL).fitLaw (Fin.removeNth j) (μL.map (Fin.removeNth j)))) +
            klDiv μ ((Measure.pi ν).fitLaw (Fin.removeNth L) (μ.map (Fin.removeNth L))) := by
          gcongr
          exact klDiv_pi_le_sum_klDiv_fitLaw_removeNth μL νL
      _ ≤ (∑ j : Fin (n + 1),
            klDiv μ ((Measure.pi ν).fitLaw (Fin.removeNth j.castSucc)
              (μ.map (Fin.removeNth j.castSucc)))) +
            klDiv μ ((Measure.pi ν).fitLaw (Fin.removeNth L) (μ.map (Fin.removeNth L))) := by
          gcongr with j
          exact hdpi j
      _ = ∑ i : Fin (n + 2),
            klDiv μ ((Measure.pi ν).fitLaw (Fin.removeNth i) (μ.map (Fin.removeNth i))) :=
          (Fin.sum_univ_castSucc fun i : Fin (n + 2) ↦
            klDiv μ ((Measure.pi ν).fitLaw (Fin.removeNth i) (μ.map (Fin.removeNth i)))).symm

/-- **Han's inequality for relative entropy**: the sum of the $n + 1$ leave-one-out marginal
relative entropies against a product measure $\bigotimes_{k = 0}^n \nu_k$ is at most
$n\,D(\mu \Vert \bigotimes_{k = 0}^n \nu_k)$. -/
theorem sum_klDiv_removeNth_le_mul_klDiv_pi {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (α k)] (μ : Measure (Π k : Fin (n + 1), α k)) [IsProbabilityMeasure μ]
    (ν : Π k : Fin (n + 1), Measure (α k)) [∀ k, IsProbabilityMeasure (ν k)] :
    ∑ i : Fin (n + 1),
      klDiv (μ.map (Fin.removeNth i)) (Measure.pi (fun j : Fin n ↦ ν (i.succAbove j))) ≤
        n * klDiv μ (Measure.pi ν) := by
  cases n with
  | zero =>
    have hν₀ : ∀ j : Fin 0, IsProbabilityMeasure (ν ((0 : Fin 1).succAbove j)) :=
      fun j ↦ inferInstance
    have := isProbabilityMeasure_map_removeNth μ 0
    rw [Fin.sum_univ_one, eq_of_subsingleton_prob (μ.map (Fin.removeNth 0))
      (Measure.pi fun j : Fin 0 ↦ ν ((0 : Fin 1).succAbove j)),
      klDiv_self, Nat.cast_zero, zero_mul]
  | succ m =>
    by_cases hfin : klDiv μ (Measure.pi ν) = ∞
    · rw [hfin, ENNReal.mul_top (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m))]
      exact le_top
    have hsum : ((m + 1 : ℕ) : ℝ≥0∞) * klDiv μ (Measure.pi ν) + klDiv μ (Measure.pi ν) =
        (∑ i : Fin (m + 2),
          klDiv (μ.map (Fin.removeNth i)) (Measure.pi (fun j ↦ ν (i.succAbove j)))) +
        ∑ i : Fin (m + 2),
          klDiv μ ((Measure.pi ν).fitLaw (Fin.removeNth i) (μ.map (Fin.removeNth i))) := by
      have hcard : ((m + 1 : ℕ) : ℝ≥0∞) * klDiv μ (Measure.pi ν) + klDiv μ (Measure.pi ν) =
          ∑ _i : Fin (m + 2), klDiv μ (Measure.pi ν) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hm : ((m + 2 : ℕ) : ℝ≥0∞) = ((m + 1 : ℕ) : ℝ≥0∞) + 1 := by
          push_cast
          ring
        rw [hm, add_one_mul]
      rw [hcard, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ klDiv_pi_eq_klDiv_removeNth_add_klDiv_fitLaw μ ν i
    have hle : (∑ i : Fin (m + 2),
          klDiv (μ.map (Fin.removeNth i)) (Measure.pi (fun j ↦ ν (i.succAbove j)))) +
        klDiv μ (Measure.pi ν) ≤
        ((m + 1 : ℕ) : ℝ≥0∞) * klDiv μ (Measure.pi ν) + klDiv μ (Measure.pi ν) := by
      rw [hsum]
      gcongr
      exact klDiv_pi_le_sum_klDiv_fitLaw_removeNth μ ν
    exact (ENNReal.add_le_add_iff_right hfin).1 hle

/-- **Han's inequality for multi-information**: on a product of $n + 1$ measurable spaces, the sum
of the $n + 1$ leave-one-out multi-informations is at most $n$ times the joint multi-information. -/
theorem sum_multiInfo_removeNth_le_mul_multiInfo {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (α k)] (μ : Measure (Π k : Fin (n + 1), α k)) [IsProbabilityMeasure μ] :
    ∑ i : Fin (n + 1), multiInfo (μ.map (Fin.removeNth i)) ≤ n * multiInfo μ := by
  have := isProbabilityMeasure_map_eval μ
  have h := sum_klDiv_removeNth_le_mul_klDiv_pi μ (fun k ↦ μ.map (Function.eval k))
  rw [← multiInfo_def] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multiInfo_def]
  congr 2
  funext j
  rw [Measure.map_map (measurable_pi_apply j) (measurable_removeNth i)]
  rfl

end ErasureTensorizationAndHan

section Witnesses

/-- The uniform probability measure on `Bool`, assigning mass $1/2$ to `false` and $1/2$ to `true`.
-/
noncomputable def uniformBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true

/-- Definitional unfolding of `uniformBoolMeasure` as an equal mixture of `Measure.dirac false`
and `Measure.dirac true`. -/
theorem uniformBoolMeasure_def :
    uniformBoolMeasure =
      (2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true :=
  (rfl)

/-- `uniformBoolMeasure` assigns mass `2⁻¹` to every singleton `{b}` in `Bool`. -/
@[simp, grind =]
theorem uniformBoolMeasure_singleton (b : Bool) :
    uniformBoolMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [uniformBoolMeasure, ENNReal.smul_def]

/-- `uniformBoolMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureUniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure where
  measure_univ := by
    have huniv : (Set.univ : Set Bool) = {false} ∪ {true} := by
      ext b
      cases b <;> simp
    rw [huniv, measure_union (by simp) (measurableSet_singleton true),
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton, ENNReal.inv_two_add_inv_two]

/-- The symmetric diagonal coupling on `Bool × Bool`, assigning mass $1/2$ to `(false, false)` and
$1/2$ to `(true, true)`. -/
noncomputable def diagonalBoolMeasure : Measure (Bool × Bool) :=
  uniformBoolMeasure.map fun b ↦ (b, b)

/-- Definitional unfolding of `diagonalBoolMeasure` as the diagonal pushforward of
`uniformBoolMeasure` on `Bool × Bool`. -/
theorem diagonalBoolMeasure_def :
    diagonalBoolMeasure = uniformBoolMeasure.map fun b ↦ (b, b) :=
  (rfl)

/-- `diagonalBoolMeasure` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureDiagonalBoolMeasure :
    IsProbabilityMeasure diagonalBoolMeasure := by
  rw [diagonalBoolMeasure_def]
  exact Measure.isProbabilityMeasure_map (by fun_prop)

/-- The first marginal of `diagonalBoolMeasure` is `uniformBoolMeasure`. -/
@[simp, grind =]
theorem fst_diagonalBoolMeasure : diagonalBoolMeasure.fst = uniformBoolMeasure := by
  rw [diagonalBoolMeasure_def]
  exact (Measure.fst_map_prodMk (X := id) (Y := id) measurable_id).trans
    Measure.map_id

/-- The second marginal of `diagonalBoolMeasure` is `uniformBoolMeasure`. -/
@[simp, grind =]
theorem snd_diagonalBoolMeasure : diagonalBoolMeasure.snd = uniformBoolMeasure := by
  rw [diagonalBoolMeasure_def]
  exact (Measure.snd_map_prodMk (X := id) (Y := id) measurable_id).trans
    Measure.map_id

/-- `diagonalBoolMeasure` assigns mass `2⁻¹` to diagonal singletons `{p}` with `p.1 = p.2` and
mass `0` to off-diagonal singletons. -/
@[simp, grind =]
theorem diagonalBoolMeasure_singleton (p : Bool × Bool) :
    diagonalBoolMeasure {p} = if p.1 = p.2 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  rw [diagonalBoolMeasure_def, Measure.map_apply (by fun_prop) (measurableSet_singleton p)]
  rcases p with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂
  · have hpre : (fun b : Bool ↦ (b, b)) ⁻¹' {(false, false)} = {false} := by ext b; cases b <;> simp
    simp [hpre]
  · have hpre : (fun b : Bool ↦ (b, b)) ⁻¹' {(false, true)} = ∅ := by ext b; cases b <;> simp
    simp [hpre]
  · have hpre : (fun b : Bool ↦ (b, b)) ⁻¹' {(true, false)} = ∅ := by ext b; cases b <;> simp
    simp [hpre]
  · have hpre : (fun b : Bool ↦ (b, b)) ⁻¹' {(true, true)} = {true} := by ext b; cases b <;> simp
    simp [hpre]

/-- Exact evaluation of the mutual information of the symmetric diagonal coupling on `Bool × Bool`:
$I(\rho_{\mathrm{diag}}) = \log 2 > 0$. -/
@[simp, grind =]
theorem mutualInfo_diagonalBoolMeasure :
    mutualInfo diagonalBoolMeasure = ENNReal.ofReal (Real.log 2) := by
  rw [mutualInfo_def, fst_diagonalBoolMeasure, snd_diagonalBoolMeasure]
  have hprod : ∀ p : Bool × Bool,
      (uniformBoolMeasure.prod uniformBoolMeasure) {p} = (4 : ℝ≥0∞)⁻¹ := by
    rintro ⟨b₁, b₂⟩
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
      ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  have hne : ∀ p : Bool × Bool, (uniformBoolMeasure.prod uniformBoolMeasure) {p} ≠ 0 := by
    intro p
    rw [hprod p]
    simp
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hne]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Measure.real,
    diagonalBoolMeasure_singleton, hprod, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  norm_num
  ring_nf

/-- Non-vacuity witness on a nontrivial space (`Bool × Bool`): there exist both a joint probability
measure with strictly positive finite mutual information ($\log 2$) and a joint probability measure
with zero mutual information. -/
theorem exists_mutualInfo_pos_and_zero :
    (∃ ρ : Measure (Bool × Bool), IsProbabilityMeasure ρ ∧ 0 < mutualInfo ρ ∧ mutualInfo ρ ≠ ∞) ∧
      ∃ σ : Measure (Bool × Bool), IsProbabilityMeasure σ ∧ mutualInfo σ = 0 := by
  refine ⟨⟨diagonalBoolMeasure, inferInstance, ?_, ?_⟩,
    ⟨uniformBoolMeasure.prod uniformBoolMeasure, inferInstance,
      mutualInfo_prod uniformBoolMeasure uniformBoolMeasure⟩⟩
  · rw [mutualInfo_diagonalBoolMeasure, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  · rw [mutualInfo_diagonalBoolMeasure]
    exact ENNReal.ofReal_ne_top

/-- The symmetric diagonal coupling on `Fin 3 → Bool`, assigning mass $1/2$ to the constant-`false`
triple and $1/2$ to the constant-`true` triple. -/
noncomputable def diagonalTripleBoolMeasure : Measure (Fin 3 → Bool) :=
  uniformBoolMeasure.map fun b _ ↦ b

/-- Definitional unfolding of `diagonalTripleBoolMeasure` as the constant-triple pushforward of
`uniformBoolMeasure` on `Fin 3 → Bool`. -/
theorem diagonalTripleBoolMeasure_def :
    diagonalTripleBoolMeasure = uniformBoolMeasure.map fun b _ ↦ b :=
  (rfl)

/-- `diagonalTripleBoolMeasure` is a probability measure on `Fin 3 → Bool`. -/
instance instIsProbabilityMeasureDiagonalTripleBoolMeasure :
    IsProbabilityMeasure diagonalTripleBoolMeasure := by
  rw [diagonalTripleBoolMeasure_def]
  exact Measure.isProbabilityMeasure_map (by fun_prop)

/-- Every coordinate marginal of `diagonalTripleBoolMeasure` is `uniformBoolMeasure`. -/
@[simp]
theorem map_eval_diagonalTripleBoolMeasure (i : Fin 3) :
    diagonalTripleBoolMeasure.map (Function.eval i) = uniformBoolMeasure := by
  rw [diagonalTripleBoolMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

/-- Exact evaluation of the multi-information of the diagonal triple coupling on `Fin 3 → Bool`:
$I_{\mathrm{tot}}(\mu_{\mathrm{diag}, 3}) = 2 \log 2$, with each leave-one-out marginal having
multi-information $\log 2$. -/
@[simp, grind =]
theorem multiInfo_diagonalTripleBoolMeasure :
    multiInfo diagonalTripleBoolMeasure = ENNReal.ofReal (2 * Real.log 2) := by
  let e : (Fin 3 → Bool) ≃ᵐ Bool × (Fin 2 → Bool) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ Bool) 0
  have hprob := isProbabilityMeasure_map_equiv diagonalTripleBoolMeasure e
  have hprob_eval := isProbabilityMeasure_map_eval (diagonalTripleBoolMeasure.map e).snd
  have hfst : (diagonalTripleBoolMeasure.map e).fst = uniformBoolMeasure := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
    exact map_eval_diagonalTripleBoolMeasure 0
  have hsnd_eq : (diagonalTripleBoolMeasure.map e).snd =
      uniformBoolMeasure.map (fun b (_ : Fin 2) ↦ b) := by
    rw [Measure.snd, Measure.map_map measurable_snd e.measurable,
      diagonalTripleBoolMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hsnd_eval : ∀ j : Fin 2,
      (diagonalTripleBoolMeasure.map e).snd.map (Function.eval j) = uniformBoolMeasure :=
    fun j ↦ by
      rw [hsnd_eq, Measure.map_map (by fun_prop) (by fun_prop)]
      exact Measure.map_id
  have hpi : (Measure.pi fun i : Fin 3 ↦ diagonalTripleBoolMeasure.map (Function.eval i)).map e =
      (diagonalTripleBoolMeasure.map e).fst.prod
        (Measure.pi fun j : Fin 2 ↦
          (diagonalTripleBoolMeasure.map e).snd.map (Function.eval j)) := by
    simp_rw [map_eval_diagonalTripleBoolMeasure]
    rw [(measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ uniformBoolMeasure) 0).map_eq, hfst]
    congr 2
    funext j
    exact (hsnd_eval j).symm
  have hmi_split : multiInfo diagonalTripleBoolMeasure =
      mutualInfo (diagonalTripleBoolMeasure.map e) +
        multiInfo (diagonalTripleBoolMeasure.map e).snd := by
    rw [multiInfo_def, ← klDiv_map_measurableEquiv diagonalTripleBoolMeasure _ e, hpi,
      klDiv_fst_prod_eq_mutualInfo_add (diagonalTripleBoolMeasure.map e)
        (Measure.pi fun j : Fin 2 ↦ (diagonalTripleBoolMeasure.map e).snd.map (Function.eval j)),
      ← multiInfo_def]
  have hmi_snd : multiInfo (diagonalTripleBoolMeasure.map e).snd =
      ENNReal.ofReal (Real.log 2) := by
    let e₂ : (Fin 2 → Bool) ≃ᵐ Bool × Bool := MeasurableEquiv.finTwoArrow
    have hmap_e₂ : (diagonalTripleBoolMeasure.map e).snd.map e₂ = diagonalBoolMeasure := by
      rw [hsnd_eq, Measure.map_map e₂.measurable (by fun_prop), diagonalBoolMeasure_def]
      rfl
    have hpi₂ : (Measure.pi fun j : Fin 2 ↦
        (diagonalTripleBoolMeasure.map e).snd.map (Function.eval j)).map e₂ =
        diagonalBoolMeasure.fst.prod diagonalBoolMeasure.snd := by
      simp_rw [hsnd_eval]
      rw [fst_diagonalBoolMeasure, snd_diagonalBoolMeasure]
      exact (MeasureTheory.measurePreserving_finTwoArrow uniformBoolMeasure).map_eq
    rw [multiInfo_def, ← klDiv_map_measurableEquiv (diagonalTripleBoolMeasure.map e).snd _ e₂,
      hmap_e₂, hpi₂, ← mutualInfo_def, mutualInfo_diagonalBoolMeasure]
  have hmi_ρ : mutualInfo (diagonalTripleBoolMeasure.map e) = ENNReal.ofReal (Real.log 2) := by
    have hproj : (diagonalTripleBoolMeasure.map e).map (Prod.map id (Function.eval (0 : Fin 2))) =
        diagonalBoolMeasure := by
      rw [diagonalTripleBoolMeasure_def, Measure.map_map (by fun_prop) e.measurable,
        Measure.map_map (by fun_prop) (by fun_prop), diagonalBoolMeasure_def]
      rfl
    have hlift : diagonalBoolMeasure.map (Prod.map id (fun (b : Bool) (_ : Fin 2) ↦ b)) =
        diagonalTripleBoolMeasure.map e := by
      rw [diagonalBoolMeasure_def, Measure.map_map (by fun_prop) (by fun_prop),
        diagonalTripleBoolMeasure_def, Measure.map_map e.measurable (by fun_prop)]
      congr 1
    refine le_antisymm ?_ ?_
    · rw [← mutualInfo_diagonalBoolMeasure, ← hlift]
      exact mutualInfo_map_prodMap_le diagonalBoolMeasure measurable_id (by fun_prop)
    · rw [← mutualInfo_diagonalBoolMeasure, ← hproj]
      exact mutualInfo_map_prodMap_le (diagonalTripleBoolMeasure.map e)
        measurable_id (measurable_pi_apply 0)
  rw [hmi_split, hmi_ρ, hmi_snd, ← ENNReal.ofReal_add (Real.log_nonneg one_le_two)
    (Real.log_nonneg one_le_two), two_mul]

/-- Non-vacuity witness for `multiInfo` on `Fin 3 → Bool`: there exist both a joint probability
measure with strictly positive finite multi-information ($2 \log 2$) and a joint probability
measure with zero multi-information. -/
theorem exists_multiInfo_pos_and_zero :
    (∃ μ : Measure (Fin 3 → Bool), IsProbabilityMeasure μ ∧ 0 < multiInfo μ ∧ multiInfo μ ≠ ∞) ∧
      ∃ ν : Measure (Fin 3 → Bool), IsProbabilityMeasure ν ∧ multiInfo ν = 0 := by
  refine ⟨⟨diagonalTripleBoolMeasure, inferInstance, ?_, ?_⟩,
    ⟨Measure.pi fun _ : Fin 3 ↦ uniformBoolMeasure, inferInstance,
      multiInfo_pi fun _ : Fin 3 ↦ uniformBoolMeasure⟩⟩
  · rw [multiInfo_diagonalTripleBoolMeasure, ENNReal.ofReal_pos]
    exact mul_pos zero_lt_two (Real.log_pos one_lt_two)
  · rw [multiInfo_diagonalTripleBoolMeasure]
    exact ENNReal.ofReal_ne_top

end Witnesses

end InformationTheory

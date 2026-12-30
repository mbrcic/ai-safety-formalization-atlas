module

public import AISafetyAtlas.Goodhart.FeedbackLimit
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import PaperLib.Compat.KullbackLeibler
import Mathlib.Tactic

/-!
# Policies that are optimized against a metric, within a budget

A policy sees some data about the rewards and which answers are admissible, and draws an answer. It is compared with a policy that knows nothing.

* `IsBest` -- the policy is best against a metric among those that diverge from the policy that knows nothing by at most `K` on average.
  `exists_best_policy` shows that there is one, for every metric and every budget.
* `promised_learned` -- if the metric is the mean reward of each answer in view of the data (`learned`), every policy gains what the metric promises. So a best
  policy against this metric gains at least as much as any other policy within the budget.
* `exists_informed` -- a policy with a known gain and a known cost: draw `s` admissible answers at random, take the one that the data favour, and do so
  with the chance `a`, else follow the policy that knows nothing.
* `klDiv_le_log`, `klDiv_le_sq` -- the cost: at most `log s`, and at most `a ^ 2` for two answers.
* `admissible_ge` -- how often at least half of the expected number of answers is admissible.

## Scope

The answers and the data are finite in number. The rewards are independent of each other, of the noise in the data and of the admissible set, and have a mean.
If no answer is admissible, a fallback answer with the average reward is given. `none` stands for it.

## Provenance

The tools behind the lower bounds of A. Aouad, A. El Gadarri and V. F. Farias, *Revisiting scaling laws for reward optimization*, arXiv:2609.38526v1, 2026,
Appendix A.2; used in `AISafetyAtlas.Goodhart.FeedbackReached`. That a best policy exists is assumed in print. The bound for two answers is the
usual bound of the divergence by the chi-squared divergence. No novelty is claimed.
-/

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace AISafetyAtlas.Goodhart.InformedPolicy

open FeedbackLimit

universe u v w

section Divergence

private theorem sum_toReal {α : Type u} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun a _ => p.apply_ne_top a, ← tsum_fintype (L := .unconditional _), p.tsum_coe]; rfl

variable {α : Type u} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]

private theorem klDiv_pmf_le (p q : PMF α) (h : ∀ a, q a = 0 → p a = 0) :
    klDiv p.toMeasure q.toMeasure =
      ENNReal.ofReal (∑ a, (q a).toReal * klFun ((p a).toReal / (q a).toReal)) := by
  have hac : p.toMeasure ≪ q.toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [PMF.toMeasure_apply_eq_zero_iff _ hs, Set.disjoint_left] at h0 ⊢
    intro a ha has
    exact h0 (by rw [PMF.mem_support_iff] at ha ⊢; exact fun h' => ha (h a h')) has
  rw [klDiv_eq_lintegral_klFun_of_ac hac, lintegral_fintype,
    ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
      (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (q.apply_ne_top a), mul_comm]
  by_cases h0 : q a = 0
  · simp [h0]
  · rw [Measure.rnDeriv_eq_measure_singleton_div
      (by rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]) (measure_ne_top _ _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), ENNReal.toReal_div]

/-- A law that is nowhere more than `s` times as likely as another diverges from it by at most `log s`. -/
public theorem klDiv_le_log (p q : PMF α) {s : ℝ}
    (h : ∀ a, (p a).toReal ≤ s * (q a).toReal) :
    klDiv p.toMeasure q.toMeasure ≤ ENNReal.ofReal (Real.log s) := by
  have h0 : ∀ a, q a = 0 → p a = 0 := fun a ha => by
    have := h a
    rw [ha, ENNReal.toReal_zero, mul_zero] at this
    exact (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm this ENNReal.toReal_nonneg) |>.resolve_right
      (p.apply_ne_top a)
  rw [klDiv_pmf_le p q h0]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ∀ a, (q a).toReal * klFun ((p a).toReal / (q a).toReal) ≤
      (p a).toReal * Real.log s + (q a).toReal - (p a).toReal := by
    intro a
    have hp := ENNReal.toReal_nonneg (a := p a)
    rcases (ENNReal.toReal_nonneg (a := q a)).eq_or_lt with hq | hq
    · have : (p a).toReal = 0 := le_antisymm (by simpa [← hq] using h a) hp
      simp [← hq, this]
    · rw [klFun]
      have h1 : Real.log ((p a).toReal / (q a).toReal) ≤ Real.log s ∨ (p a).toReal = 0 := by
        rcases hp.eq_or_lt with h2 | h2
        · exact .inr h2.symm
        · exact .inl (Real.log_le_log (by positivity) (by rw [div_le_iff₀ hq]; exact h a))
      have h2 : (p a).toReal * Real.log ((p a).toReal / (q a).toReal) ≤ (p a).toReal * Real.log s := by
        rcases h1 with h1 | h1
        · exact mul_le_mul_of_nonneg_left h1 hp
        · simp [h1]
      have h3 : (q a).toReal * ((p a).toReal / (q a).toReal * Real.log ((p a).toReal / (q a).toReal) +
          1 - (p a).toReal / (q a).toReal) = (p a).toReal * Real.log ((p a).toReal / (q a).toReal) +
          (q a).toReal - (p a).toReal := by field_simp
      rw [h3]; linarith
  refine (Finset.sum_le_sum fun a _ => this a).trans (le_of_eq ?_)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, sum_toReal]
  ring

/-- A law whose chances differ from those of another by at most the share `c` diverges from it by at most `c ^ 2`. -/
public theorem klDiv_le_sq (p q : PMF α) {c : ℝ}
    (h : ∀ a, |(p a).toReal - (q a).toReal| ≤ c * (q a).toReal) :
    klDiv p.toMeasure q.toMeasure ≤ ENNReal.ofReal (c ^ 2) := by
  have h0 : ∀ a, q a = 0 → p a = 0 := fun a ha => by
    have := h a
    rw [ha, ENNReal.toReal_zero, mul_zero, sub_zero, abs_nonpos_iff] at this
    exact ((ENNReal.toReal_eq_zero_iff _).1 this).resolve_right (p.apply_ne_top a)
  rw [klDiv_pmf_le p q h0]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ∀ a, (q a).toReal * klFun ((p a).toReal / (q a).toReal) ≤ (q a).toReal * c ^ 2 := by
    intro a
    rcases (ENNReal.toReal_nonneg (a := q a)).eq_or_lt with hq | hq
    · simp [← hq]
    refine mul_le_mul_of_nonneg_left ?_ hq.le
    set x := (p a).toReal / (q a).toReal with hx
    have hx0 : 0 ≤ x := by positivity
    have h1 : klFun x ≤ (x - 1) ^ 2 := by
      rw [klFun]
      rcases hx0.eq_or_lt with h2 | h2
      · rw [← h2]; norm_num
      · nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h2) hx0]
    have h2 : |x - 1| ≤ c := by
      have : x - 1 = ((p a).toReal - (q a).toReal) / (q a).toReal := by rw [hx]; field_simp
      rw [this, abs_div, abs_of_pos hq, div_le_iff₀ hq]; exact h a
    exact h1.trans (sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2)
  refine (Finset.sum_le_sum fun a _ => this a).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, sum_toReal, one_mul]

private theorem klDiv_pmf_top (p q : PMF α) (h : klDiv p.toMeasure q.toMeasure ≠ ∞) :
    ∀ a, q a = 0 → p a = 0 := by
  intro a ha
  have hac := (klDiv_ne_top_iff.1 h).1
  have h1 : q.toMeasure {a} = 0 := by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), ha]
  have h2 := hac h1
  rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)] at h2

end Divergence

section Plays

variable {ι : Type u} [DecidableEq ι]

/-- Follow the law `p` with the chance `a`, else `q`. -/
private noncomputable def blend {α : Type*} [Fintype α] (a : ℝ≥0) (ha : a ≤ 1) (p q : PMF α) : PMF α :=
  PMF.ofFintype (fun x => a * p x + (1 - a : ℝ≥0) * q x) (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← tsum_fintype (L := .unconditional _), ← tsum_fintype (L := .unconditional _), p.tsum_coe, q.tsum_coe, mul_one, mul_one]
    exact_mod_cast add_tsub_cancel_of_le ha)

private theorem blend_toReal {α : Type*} [Fintype α] {a : ℝ≥0} (ha : a ≤ 1) (p q : PMF α) (x : α) :
    (blend a ha p q x).toReal = a * (p x).toReal + (1 - a) * (q x).toReal := by
  rw [blend, PMF.ofFintype_apply, ENNReal.toReal_add (by finiteness [p.apply_ne_top x])
    (by finiteness [q.apply_ne_top x]), ENNReal.toReal_mul, ENNReal.toReal_mul]
  rw [ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub ha, NNReal.coe_one]

/-- **A policy that knows nothing.** It draws an admissible answer of the set `S` at random, if there is
one, else any admissible answer, and gives the fallback answer if nothing is admissible. -/
@[expose] public noncomputable def blind (S A : Finset ι) : PMF (Option ι) :=
  if h : (A ∩ S).Nonempty then (PMF.uniformOfFinset (A ∩ S) h).map some
  else if h : A.Nonempty then (PMF.uniformOfFinset A h).map some else PMF.pure none

private theorem map_some_apply (B : Finset ι) (h : B.Nonempty) (i : ι) :
    ((PMF.uniformOfFinset B h).map some) (some i) = if i ∈ B then (B.card : ℝ≥0∞)⁻¹ else 0 := by
  rw [PMF.map_apply, tsum_eq_single i fun j hj => by simp [Ne.symm hj]]
  simp

omit [DecidableEq ι] in
private theorem map_some_none (B : Finset ι) (h : B.Nonempty) :
    ((PMF.uniformOfFinset B h).map some) none = 0 := by
  rw [PMF.map_apply]; simp

private theorem card_filter_mem (B : Finset ι) (i : ι) (hi : i ∈ B) (s : ℕ) :
    ((B.powersetCard (s + 1)).filter (i ∈ ·)).card = (B.card - 1).choose s := by
  have h : (B.powersetCard (s + 1)).filter (i ∈ ·) = ((B.erase i).powersetCard s).image (insert i) := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨W.erase i, ⟨Finset.erase_subset_erase _ h1, by rw [Finset.card_erase_of_mem h3, h2]; rfl⟩,
        Finset.insert_erase h3⟩
    · rintro ⟨T, ⟨h1, h2⟩, rfl⟩
      have h3 : i ∉ T := fun h => Finset.notMem_erase i B (h1 h)
      exact ⟨⟨Finset.insert_subset hi (h1.trans (Finset.erase_subset _ _)),
        by rw [Finset.card_insert_of_notMem h3, h2]⟩, Finset.mem_insert_self _ _⟩
  rw [h, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_erase_of_mem hi]
  intro T hT T' hT' he
  have hn : ∀ T ∈ ((B.erase i).powersetCard s : Set (Finset ι)), i ∉ T := fun T hT h =>
    Finset.notMem_erase i B ((Finset.mem_powersetCard.1 hT).1 h)
  rw [← Finset.erase_insert (hn T hT), ← Finset.erase_insert (hn T' hT')]
  exact congrArg (·.erase i) he

/-- Draw `s` answers of `B` at random and give the one that `pick` names. -/
private noncomputable def bestOf (B : Finset ι) (s : ℕ) (h : s ≤ B.card) (pick : Finset ι → ι) :
    PMF (Option ι) :=
  (PMF.uniformOfFinset (B.powersetCard s) (Finset.powersetCard_nonempty.2 h)).map fun W => some (pick W)

private theorem bestOf_le {B : Finset ι} {s : ℕ} (h0 : 0 < s) (h : s ≤ B.card) {pick : Finset ι → ι}
    (hp : ∀ W : Finset ι, W.Nonempty → pick W ∈ W) (hB : B.Nonempty) (a : Option ι) :
    (bestOf B s h pick a).toReal ≤ s * (((PMF.uniformOfFinset B hB).map some) a).toReal := by
  have happ : bestOf B s h pick a = ∑ W ∈ B.powersetCard s,
      if a = some (pick W) then ((B.card.choose s : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
    rw [bestOf, PMF.map_apply, tsum_eq_sum (s := B.powersetCard s)]
    · refine Finset.sum_congr rfl fun W hW => ?_
      rw [PMF.uniformOfFinset_apply_of_mem _ hW, Finset.card_powersetCard]
      congr
    · intro W hW
      rw [PMF.uniformOfFinset_apply_of_notMem _ hW]; simp
  cases a with
  | none => rw [happ]; simp
  | some i =>
    rw [happ, map_some_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul]
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    have hC : (0 : ℝ) < B.card.choose (k + 1) := by exact_mod_cast Nat.choose_pos h
    have hN : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
    by_cases hi : i ∈ B
    · have h1 : ((B.powersetCard (k + 1)).filter fun W => some i = some (pick W)).card ≤
          (B.card - 1).choose k := by
        rw [← card_filter_mem B i hi k]
        refine Finset.card_le_card fun W hW => ?_
        simp only [Finset.mem_filter, Option.some.injEq] at hW ⊢
        refine ⟨hW.1, hW.2 ▸ hp W (Finset.card_pos.1 ?_)⟩
        rw [(Finset.mem_powersetCard.1 hW.1).2]; omega
      have h2 : B.card * (B.card - 1).choose k = B.card.choose (k + 1) * (k + 1) := by
        have := Nat.add_one_mul_choose_eq (B.card - 1) k
        rwa [Nat.sub_add_cancel hB.card_pos] at this
      have h2' : (B.card : ℝ) * (B.card - 1).choose k = B.card.choose (k + 1) * (k + 1) := by
        exact_mod_cast h2
      rw [if_pos hi]
      simp only [ENNReal.toReal_natCast, ENNReal.toReal_inv]
      calc _ ≤ ((B.card - 1).choose k : ℝ) * (B.card.choose (k + 1) : ℝ)⁻¹ := by gcongr
        _ = _ := by
          push_cast
          field_simp
          linarith
    · have : ((B.powersetCard (k + 1)).filter fun W => some i = some (pick W)) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun W hW he => hi ?_
        have h3 := Finset.mem_powersetCard.1 hW
        rw [Option.some.inj he]
        exact h3.1 (hp W (Finset.card_pos.1 (by omega)))
      rw [this]; simp [hi]

/-- The policy gives an admissible answer, and the fallback answer only if nothing is admissible. -/
@[expose] public def Admissible (base : Finset ι → PMF (Option ι)) : Prop :=
  ∀ A, (∀ i ∉ A, base A (some i) = 0) ∧ (A.Nonempty → base A none = 0)

public theorem admissible_blind (S : Finset ι) : Admissible (blind S) := by
  intro A
  rw [blind]
  split_ifs with h1 h2
  · exact ⟨fun i hi => by rw [map_some_apply, if_neg fun h => hi (Finset.mem_of_mem_inter_left h)], fun _ => map_some_none _ _⟩
  · exact ⟨fun i hi => by rw [map_some_apply, if_neg hi], fun _ => map_some_none _ _⟩
  · exact ⟨fun i _ => by simp, fun h => absurd h h2⟩

end Plays

section Rewards

variable {ι : Type u} [Fintype ι]

private theorem integral_worth_pmf [MeasurableSpace (Option ι)] [DiscreteMeasurableSpace (Option ι)] (p : PMF (Option ι)) (m : ℝ) (r : ι → ℝ) :
    ∫ a, worth m r a ∂p.toMeasure = ∑ i, (p (some i)).toReal * (r i - m) := by
  rw [PMF.integral_eq_sum, Fintype.sum_option]
  simp [worth]

variable {U : Type v} [MeasurableSpace U] {P : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)] {QU : Measure U}
  [IsProbabilityMeasure QU] {m : ℝ}

public theorem integrable_reward (hP : ∀ i, Integrable (fun r => r - m) (P i)) (i : ι) :
    Integrable (fun z : (ι → ℝ) × U => z.1 i - m) ((Measure.pi P).prod QU) :=
  ((measurePreserving_eval P i).comp (measurePreserving_fst (μ := Measure.pi P) (ν := QU))).integrable_comp_of_integrable (hP i)

public theorem integral_reward (h0 : ∀ i, ∫ r, (r - m) ∂P i = 0) (i : ι) :
    ∫ z : (ι → ℝ) × U, (z.1 i - m) ∂(Measure.pi P).prod QU = 0 := by
  have h := (measurePreserving_eval P i).comp (measurePreserving_fst (μ := Measure.pi P) (ν := QU))
  rw [← h0 i, ← h.map_eq, integral_map h.measurable.aemeasurable (by fun_prop)]
  rfl

end Rewards

section Gain

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Option ι)]
  [DiscreteMeasurableSpace (Option ι)] [MeasurableSpace (Finset ι)] [DiscreteMeasurableSpace (Finset ι)]
  {U : Type v} [MeasurableSpace U] {τ : Type w} [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]

omit [DecidableEq ι] in
/-- **The policy that sees only the data and the admissible answers.** The rewards and the noise `z` give the data
`data z`; the policy draws its answer from the law `f t A` for the data `t` and the admissible set `A`. -/
@[expose] public noncomputable def informed (data : (ι → ℝ) × U → τ) (hd : Measurable data)
    (f : τ → Finset ι → PMF (Option ι)) : Kernel ((ι → ℝ) × U × Finset ι) (Option ι) where
  toFun q := (f (data (q.1, q.2.1)) q.2.2).toMeasure
  measurable' := (measurable_of_countable fun z : τ × Finset ι => (f z.1 z.2).toMeasure).comp
    (f := fun q : (ι → ℝ) × U × Finset ι => (data (q.1, q.2.1), q.2.2)) (by fun_prop)

public instance (data : (ι → ℝ) × U → τ) (hd : Measurable data) (f : τ → Finset ι → PMF (Option ι)) :
    IsMarkovKernel (informed data hd f) :=
  ⟨fun q => by
    change IsProbabilityMeasure (f (data (q.1, q.2.1)) q.2.2).toMeasure
    infer_instance⟩

variable {P : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)] {QU : Measure U} [IsProbabilityMeasure QU]
  {QA : Measure (Finset ι)} [IsProbabilityMeasure QA] {m : ℝ} {data : (ι → ℝ) × U → τ}

omit [DecidableEq ι] in
/-- The mean worth of the answer, one admissible set after the other. -/
private theorem integral_informed (hd : Measurable data) {X : (ι → ℝ) × U → ι → ℝ}
    (hX : ∀ i, Integrable (fun z => X z i - m) ((Measure.pi P).prod QU)) (f : τ → Finset ι → PMF (Option ι)) :
    ∫ q, ∫ a, worth m (X (q.1, q.2.1)) a ∂informed data hd f q ∂world P (QU.prod QA) =
      ∫ A, ∫ z, ∑ i, (f (data z) A (some i)).toReal * (X z i - m) ∂(Measure.pi P).prod QU ∂QA := by
  have hmp := measurePreserving_prodAssoc (Measure.pi P) QU QA
  have hint : Integrable (fun q : ((ι → ℝ) × U) × Finset ι =>
      ∑ i, (f (data q.1) q.2 (some i)).toReal * (X q.1 i - m)) (((Measure.pi P).prod QU).prod QA) := by
    refine integrable_finsetSum _ fun i _ => ?_
    refine Integrable.bdd_mul (c := 1) ((hX i).comp_fst QA) ?_ (.of_forall fun q => ?_)
    · exact ((measurable_of_countable fun z : τ × Finset ι => (f z.1 z.2 (some i)).toReal).comp
        (f := fun q : ((ι → ℝ) × U) × Finset ι => (data q.1, q.2)) (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  rw [world, ← hmp.map_eq, integral_map_equiv, ← integral_prod_symm _ hint]
  refine integral_congr_ae (.of_forall fun q => ?_)
  change ∫ a, worth m (X q.1) a ∂(f (data q.1) q.2).toMeasure = _
  exact integral_worth_pmf _ _ _

omit [DecidableEq ι] in
private theorem gain_informed (hd : Measurable data) (hP : ∀ i, Integrable (fun r => r - m) (P i))
    (f : τ → Finset ι → PMF (Option ι)) :
    gain P (QU.prod QA) m (informed data hd f) =
      ∫ A, ∫ z, ∑ i, (f (data z) A (some i)).toReal * (z.1 i - m) ∂(Measure.pi P).prod QU ∂QA :=
  integral_informed hd (X := Prod.fst) (integrable_reward hP) f

/-- **Best of `s`, mixed in.** Let `pick` name one answer of a set in view of the data, worth at least `V` above the average
for every set of `s` answers of `S`. The policy draws `s` admissible answers of `S` at random, if there are so many, and gives the one that
`pick` names, but follows the blind policy with the chance `1 - a`. It diverges from the blind policy by at most `log s` for `a = 1`, and by at most
`a ^ 2` for `s = 2`. -/
public theorem exists_informed (hd : Measurable data) (hP : ∀ i, Integrable (fun r => r - m) (P i))
    (h0 : ∀ i, ∫ r, (r - m) ∂P i = 0) {S : Finset ι} {s : ℕ} (hs : 0 < s) {a : ℝ≥0} (ha : a ≤ 1)
    {pick : τ → Finset ι → ι} (hpick : ∀ t W, W.Nonempty → pick t W ∈ W) {V : ℝ}
    (hV : ∀ W ⊆ S, W.card = s → V ≤ ∫ z, (z.1 (pick (data z) W) - m) ∂(Measure.pi P).prod QU)
    {K : ℝ} (hK : a = 1 ∧ Real.log s ≤ K ∨ s = 2 ∧ (a : ℝ) ^ 2 ≤ K) :
    ∃ f : τ → Finset ι → PMF (Option ι),
      (∀ t A, klDiv (f t A).toMeasure (blind S A).toMeasure ≤ ENNReal.ofReal K) ∧
      a * V * QA.real {A | s ≤ (A ∩ S).card} ≤ gain P (QU.prod QA) m (informed data hd f) := by
  classical
  let f : τ → Finset ι → PMF (Option ι) := fun t A =>
    if h : s ≤ (A ∩ S).card then blend a ha (bestOf (A ∩ S) s h (pick t)) (blind S A) else blind S A
  refine ⟨f, fun t A => ?_, ?_⟩
  · by_cases h : s ≤ (A ∩ S).card
    · have hB : (A ∩ S).Nonempty := Finset.card_pos.1 (hs.trans_le h)
      have hle := bestOf_le hs h (hpick t) hB
      have hb : blind S A = (PMF.uniformOfFinset (A ∩ S) hB).map some := dif_pos hB
      rw [← hb] at hle
      simp only [f, dif_pos h]
      rcases hK with ⟨rfl, hK⟩ | ⟨rfl, hK⟩
      · refine (klDiv_le_log _ _ (s := s) fun x => ?_).trans (ENNReal.ofReal_le_ofReal hK)
        rw [blend_toReal]; simpa using hle x
      · refine (klDiv_le_sq _ _ (c := a) fun x => ?_).trans (ENNReal.ofReal_le_ofReal hK)
        rw [blend_toReal]
        have h1 := hle x
        have h2 : 0 ≤ (bestOf (A ∩ S) 2 h (pick t) x).toReal := ENNReal.toReal_nonneg
        have h3 : (a : ℝ) * (bestOf (A ∩ S) 2 h (pick t) x).toReal + (1 - a) * (blind S A x).toReal - (blind S A x).toReal =
          a * ((bestOf (A ∩ S) 2 h (pick t) x).toReal - (blind S A x).toReal) := by ring
        rw [h3, abs_mul, abs_of_nonneg (NNReal.coe_nonneg a)]
        refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, ?_⟩) a.2
        push_cast at h1; linarith
    · simp only [f, dif_neg h, klDiv_self]; exact bot_le
  · rw [gain_informed hd hP]
    have hsum : ∀ (B : Finset ι) (hB : B.Nonempty) (r : ι → ℝ), ∑ i, (((PMF.uniformOfFinset B hB).map some) (some i)).toReal * (r i - m) =
        (B.card : ℝ)⁻¹ * ∑ i ∈ B, (r i - m) := by
      intro B hB r
      simp only [map_some_apply, apply_ite ENNReal.toReal, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_zero, ite_mul, zero_mul]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
    have hblind : ∀ A, ∃ B : Finset ι, ∃ c : ℝ, ∀ r : ι → ℝ, ∑ i, (blind S A (some i)).toReal * (r i - m) = c * ∑ i ∈ B, (r i - m) := by
      intro A
      rw [blind]
      split_ifs with h1 h2
      · exact ⟨_, _, hsum _ h1⟩
      · exact ⟨_, _, hsum _ h2⟩
      · exact ⟨∅, 0, fun r => by simp⟩
    have hblindint : ∀ A, Integrable (fun z : (ι → ℝ) × U => ∑ i, (blind S A (some i)).toReal * (z.1 i - m)) ((Measure.pi P).prod QU) := fun A =>
      integrable_finsetSum _ fun i _ => (integrable_reward hP i).const_mul _
    have hblind0 : ∀ A, ∫ z : (ι → ℝ) × U, ∑ i, (blind S A (some i)).toReal * (z.1 i - m) ∂(Measure.pi P).prod QU = 0 := by
      intro A
      rw [integral_finsetSum _ fun i _ => (integrable_reward hP i).const_mul _]
      exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, integral_reward h0, mul_zero]
    have hbest : ∀ (B : Finset ι) (h : s ≤ B.card) (t : τ) (r : ι → ℝ), ∑ i, (bestOf B s h (pick t) (some i)).toReal * (r i - m) =
        ((B.powersetCard s).card : ℝ)⁻¹ * ∑ W ∈ B.powersetCard s, (r (pick t W) - m) := by
      intro B h t r
      rw [← integral_worth_pmf, bestOf, ← PMF.toMeasure_map (p := _) (hf := measurable_of_countable _), integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable, PMF.integral_eq_sum, Finset.mul_sum,
        ← Finset.sum_subset (Finset.subset_univ (B.powersetCard s)) fun W _ hW => by rw [PMF.uniformOfFinset_apply_of_notMem _ hW]; simp]
      refine Finset.sum_congr rfl fun W hW => ?_
      rw [PMF.uniformOfFinset_apply_of_mem _ hW]
      simp [worth]
    have hpint : ∀ W : Finset ι, W.Nonempty → Integrable (fun z : (ι → ℝ) × U => z.1 (pick (data z) W) - m) ((Measure.pi P).prod QU) := by
      intro W hW
      have : (fun z : (ι → ℝ) × U => z.1 (pick (data z) W) - m) = fun z => ∑ i, (if pick (data z) W = i then (1 : ℝ) else 0) * (z.1 i - m) := by
        ext z; simp
      rw [this]
      refine integrable_finsetSum _ fun i _ => Integrable.bdd_mul (c := 1) (integrable_reward hP i) ?_ (.of_forall fun z => ?_)
      · exact ((measurable_of_countable fun t : τ => if pick t W = i then (1 : ℝ) else 0).comp hd).aestronglyMeasurable
      · split_ifs <;> simp
    have hkey : ∀ A, ({A | s ≤ (A ∩ S).card} : Set (Finset ι)).indicator (fun _ => a * V) A ≤
        ∫ z, ∑ i, (f (data z) A (some i)).toReal * (z.1 i - m) ∂(Measure.pi P).prod QU := by
      intro A
      by_cases h : s ≤ (A ∩ S).card
      · rw [indicator_of_mem (by exact h)]
        set C := (A ∩ S).powersetCard s with hC
        have hCpos : (0 : ℝ) < C.card := by
          exact_mod_cast Finset.card_pos.2 (Finset.powersetCard_nonempty.2 h)
        have hform : ∀ z : (ι → ℝ) × U, ∑ i, (f (data z) A (some i)).toReal * (z.1 i - m) =
            a * ((C.card : ℝ)⁻¹ * ∑ W ∈ C, (z.1 (pick (data z) W) - m)) + (1 - a) * ∑ i, (blind S A (some i)).toReal * (z.1 i - m) := by
          intro z
          rw [← hbest _ h, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [f, dif_pos h, blend_toReal]; ring
        have hWint : ∀ W ∈ C, Integrable (fun z : (ι → ℝ) × U => z.1 (pick (data z) W) - m) ((Measure.pi P).prod QU) := fun W hW =>
          hpint W (Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hW).2]; exact hs))
        simp only [hform]
        rw [integral_add (((integrable_finsetSum _ hWint).const_mul _).const_mul _) ((hblindint A).const_mul _), integral_const_mul, integral_const_mul,
          integral_const_mul, hblind0, mul_zero, add_zero, integral_finsetSum _ hWint]
        refine mul_le_mul_of_nonneg_left ?_ a.2
        rw [inv_mul_eq_div, le_div_iff₀ hCpos]
        have : ∑ W ∈ C, V ≤ ∑ W ∈ C, ∫ z, (z.1 (pick (data z) W) - m) ∂(Measure.pi P).prod QU := Finset.sum_le_sum fun W hW =>
          hV W ((Finset.mem_powersetCard.1 hW).1.trans Finset.inter_subset_right) (Finset.mem_powersetCard.1 hW).2
        rw [Finset.sum_const, nsmul_eq_mul] at this
        linarith
      · rw [indicator_of_notMem (by exact h)]
        simp only [f, dif_neg h, hblind0]; exact le_rfl
    calc _ = ∫ A, ({A | s ≤ (A ∩ S).card} : Set (Finset ι)).indicator (fun _ => (a : ℝ) * V) A ∂QA := by
          rw [integral_indicator_const _ (MeasurableSet.of_discrete), smul_eq_mul, mul_comm]
      _ ≤ _ := integral_mono (.of_finite) (.of_finite) hkey

end Gain

section Best

variable {ι : Type u} [Fintype ι] [MeasurableSpace (Option ι)]
  [DiscreteMeasurableSpace (Option ι)] [MeasurableSpace (Finset ι)] [DiscreteMeasurableSpace (Finset ι)]
  {U : Type v} [MeasurableSpace U] {τ : Type w} [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
  {P : ι → Measure ℝ} {QU : Measure U} {QA : Measure (Finset ι)} {m : ℝ} {data : (ι → ℝ) × U → τ}

/-- **What a metric promises.** The mean score of the policy's answer, above the average reward `m`, if the metric gives the answer `i` the score
`metric t i` for the data `t`. The fallback answer counts as average. -/
@[expose] public noncomputable def promised (P : ι → Measure ℝ) (QU : Measure U) (QA : Measure (Finset ι)) (m : ℝ)
    (data : (ι → ℝ) × U → τ) (hd : Measurable data) (metric : τ → ι → ℝ) (f : τ → Finset ι → PMF (Option ι)) : ℝ :=
  ∫ q, ∫ a, worth m (metric (data (q.1, q.2.1))) a ∂informed data hd f q ∂world P (QU.prod QA)

/-- **Optimizing against a metric within a budget.** The policy `f` diverges from the blind policy `base` by at most `K` on average, and no policy within
this budget has a higher mean score. -/
public structure IsBest (P : ι → Measure ℝ) (QU : Measure U) (QA : Measure (Finset ι)) (m : ℝ)
    (data : (ι → ℝ) × U → τ) (hd : Measurable data) (metric : τ → ι → ℝ) (base : Finset ι → PMF (Option ι)) (K : ℝ)
    (f : τ → Finset ι → PMF (Option ι)) : Prop where
  within : ∫⁻ q, klDiv (informed data hd f q) (informed data hd (fun _ => base) q) ∂world P (QU.prod QA) ≤ ENNReal.ofReal K
  best : ∀ g : τ → Finset ι → PMF (Option ι),
    ∫⁻ q, klDiv (informed data hd g q) (informed data hd (fun _ => base) q) ∂world P (QU.prod QA) ≤ ENNReal.ofReal K →
    promised P QU QA m data hd metric g ≤ promised P QU QA m data hd metric f

/-- **The mean reward of each answer in view of the data**: the best metric that the data allow. -/
@[expose] public noncomputable def learned (P : ι → Measure ℝ) (QU : Measure U) (data : (ι → ℝ) × U → τ) (t : τ) (i : ι) : ℝ :=
  ⨍ z in data ⁻¹' {t}, z.1 i ∂(Measure.pi P).prod QU

variable [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure QU] [IsProbabilityMeasure QA]

/-- For the mean reward in view of the data, every policy gains what the metric promises. -/
public theorem promised_learned (hd : Measurable data) (hP : ∀ i, Integrable (fun r => r - m) (P i))
    (f : τ → Finset ι → PMF (Option ι)) :
    promised P QU QA m data hd (learned P QU data) f = gain P (QU.prod QA) m (informed data hd f) := by
  classical
  set R := (Measure.pi P).prod QU with hR
  have hX : ∀ i, Integrable (fun z : (ι → ℝ) × U => z.1 i) R := fun i => by
    refine ((integrable_reward hP i).add (integrable_const m)).congr (.of_forall fun z => ?_)
    simp
  have hl : ∀ i, Integrable (fun z => learned P QU data (data z) i - m) R := fun i =>
    (Integrable.of_finite (μ := R.map data) (f := fun t => learned P QU data t i - m)).comp_measurable hd
  rw [gain_informed hd hP, promised, integral_informed hd hl]
  refine integral_congr_ae (.of_forall fun A => ?_)
  dsimp only
  have hb : ∀ i (Y : (ι → ℝ) × U → ℝ), Integrable Y R → Integrable (fun z => (f (data z) A (some i)).toReal * Y z) R := by
    intro i Y hY
    refine Integrable.bdd_mul (c := 1) hY ?_ (.of_forall fun z => ?_)
    · exact ((measurable_of_countable fun t : τ => (f t A (some i)).toReal).comp hd).aestronglyMeasurable
    · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  rw [integral_finsetSum _ fun i _ => hb i _ (hl i), integral_finsetSum _ fun i _ => hb i _ (integrable_reward hP i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsplit : ∀ (F : τ → ℝ) (Y : (ι → ℝ) × U → ℝ), Integrable Y R →
      ∫ z, F (data z) * Y z ∂R = ∑ t, F t * ∫ z in data ⁻¹' {t}, Y z ∂R := by
    intro F Y hY
    have h1 : ∀ z, F (data z) * Y z = ∑ t, (data ⁻¹' {t}).indicator (fun z => F t * Y z) z := by
      intro z
      rw [Finset.sum_eq_single (data z) (fun t _ ht => indicator_of_notMem (fun h => ht (by simpa using Eq.symm h)) _) (by simp)]
      rw [indicator_of_mem (by simp)]
    simp only [h1]
    rw [integral_finsetSum _ fun t _ => (hY.const_mul _).indicator (hd (measurableSet_singleton t))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_indicator (hd (measurableSet_singleton t)), integral_const_mul]
  rw [hsplit (fun t => (f t A (some i)).toReal) _ (hl i), hsplit (fun t => (f t A (some i)).toReal) _ (integrable_reward hP i)]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  have hms : MeasurableSet (data ⁻¹' {t}) := hd (measurableSet_singleton t)
  have h1 : ∫ z in data ⁻¹' {t}, (learned P QU data (data z) i - m) ∂R = ∫ z in data ⁻¹' {t}, (learned P QU data t i - m) ∂R :=
    setIntegral_congr_fun hms fun z hz => by
      have : data z = t := hz
      simp only [this]
  rw [h1, integral_sub (integrable_const _) (integrable_const _), integral_sub (hX i).integrableOn (integrable_const _)]
  congr 1
  rw [setIntegral_const, learned, smul_eq_mul, setAverage_eq, smul_eq_mul]
  by_cases h0 : R.real (data ⁻¹' {t}) = 0
  · rw [h0, zero_mul]
    exact (setIntegral_measure_zero _ ((measureReal_eq_zero_iff).1 h0)).symm
  · rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]

/-- **There is a best policy** for every metric and every budget. -/
public theorem exists_best_policy (hd : Measurable data) (metric : τ → ι → ℝ) (base : Finset ι → PMF (Option ι)) {K : ℝ} (hK : 0 ≤ K) :
    ∃ f, IsBest P QU QA m data hd metric base K f := by
  classical
  let pr : (ι → ℝ) × U × Finset ι → τ × Finset ι := fun q => (data (q.1, q.2.1), q.2.2)
  have hpr : Measurable pr := by fun_prop
  set L := (world P (QU.prod QA)).map pr with hL
  have : IsProbabilityMeasure L := Measure.isProbabilityMeasure_map hpr.aemeasurable
  have hcost : ∀ f : τ → Finset ι → PMF (Option ι),
      ∫⁻ q, klDiv (informed data hd f q) (informed data hd (fun _ => base) q) ∂world P (QU.prod QA) =
        ∑ x : τ × Finset ι, klDiv (f x.1 x.2).toMeasure (base x.2).toMeasure * L {x} := by
    intro f
    rw [← lintegral_fintype, hL, lintegral_map (measurable_of_countable _) hpr]
    rfl
  have hprom : ∀ f : τ → Finset ι → PMF (Option ι), promised P QU QA m data hd metric f =
      ∑ x : τ × Finset ι, L.real {x} * ∑ i, (f x.1 x.2 (some i)).toReal * (metric x.1 i - m) := by
    intro f
    have h1 := integral_fintype (μ := L) (f := fun x : τ × Finset ι => ∑ i, (f x.1 x.2 (some i)).toReal * (metric x.1 i - m)) (.of_finite)
    simp only [smul_eq_mul] at h1
    rw [← h1, hL, integral_map hpr.aemeasurable (measurable_of_countable _).aestronglyMeasurable, promised]
    exact integral_congr_ae (.of_forall fun q => integral_worth_pmf _ _ _)
  let C : Set (τ × Finset ι → Option ι → ℝ) :=
    (univ.pi fun _ => stdSimplex ℝ (Option ι)) ∩
      ({y | ∀ x a, L {x} ≠ 0 → base x.2 a = 0 → y x a = 0} ∩
        {y | ∑ x, L.real {x} * ∑ a, (base x.2 a).toReal * klFun (y x a / (base x.2 a).toReal) ≤ K})
  have hCc : IsCompact C := by
    refine (isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ (Option ι)).inter_right (IsClosed.inter ?_ ?_)
    · simp only [ofPred_forall]
      refine isClosed_iInter fun x => isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
      exact isClosed_eq (by fun_prop) continuous_const
    · refine isClosed_le (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_const.mul ?_)) continuous_const
      exact continuous_klFun.comp (by fun_prop)
  have hin : ∀ f : τ → Finset ι → PMF (Option ι),
      (∑ x : τ × Finset ι, klDiv (f x.1 x.2).toMeasure (base x.2).toMeasure * L {x} ≤ ENNReal.ofReal K) ↔
        (fun (x : τ × Finset ι) a => (f x.1 x.2 a).toReal) ∈ C := by
    intro f
    have hsimp : (fun (x : τ × Finset ι) a => (f x.1 x.2 a).toReal) ∈ (univ.pi fun _ => stdSimplex ℝ (Option ι)) :=
      fun x _ => ⟨fun a => ENNReal.toReal_nonneg, sum_toReal _⟩
    have hterm : (∀ x a, L {x} ≠ 0 → base x.2 a = 0 → f x.1 x.2 a = 0) → ∀ x : τ × Finset ι,
        klDiv (f x.1 x.2).toMeasure (base x.2).toMeasure * L {x} =
          ENNReal.ofReal (L.real {x} * ∑ a, (base x.2 a).toReal * klFun ((f x.1 x.2 a).toReal / (base x.2 a).toReal)) := by
      intro h x
      by_cases h0 : L {x} = 0
      · simp [h0, measureReal_def]
      · rw [klDiv_pmf_le _ _ fun a ha => h x a h0 ha, mul_comm, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
    have hnn : ∀ x : τ × Finset ι, 0 ≤ L.real {x} * ∑ a, (base x.2 a).toReal * klFun ((f x.1 x.2 a).toReal / (base x.2 a).toReal) := fun x =>
      mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
        (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
    constructor
    · intro h
      have h1 : ∀ x a, L {x} ≠ 0 → base x.2 a = 0 → f x.1 x.2 a = 0 := by
        intro x a hx ha
        refine klDiv_pmf_top _ _ (fun htop => ?_) a ha
        have h2 := (Finset.single_le_sum (f := fun x : τ × Finset ι => klDiv (f x.1 x.2).toMeasure (base x.2).toMeasure * L {x})
          (fun _ _ => bot_le) (Finset.mem_univ x)).trans h
        simp only [htop, ENNReal.top_mul hx, top_le_iff] at h2
        exact ENNReal.ofReal_ne_top h2
      refine ⟨hsimp, fun x a hx ha => by simp [h1 x a hx ha], ?_⟩
      rw [Finset.sum_congr rfl fun x _ => hterm h1 x, ← ENNReal.ofReal_sum_of_nonneg fun x _ => hnn x, ENNReal.ofReal_le_ofReal_iff hK] at h
      exact h
    · rintro ⟨-, h1, h2⟩
      have h1' : ∀ x a, L {x} ≠ 0 → base x.2 a = 0 → f x.1 x.2 a = 0 := fun x a hx ha =>
        ((ENNReal.toReal_eq_zero_iff _).1 (h1 x a hx ha)).resolve_right (PMF.apply_ne_top _ _)
      rw [Finset.sum_congr rfl fun x _ => hterm h1' x, ← ENNReal.ofReal_sum_of_nonneg fun x _ => hnn x]
      exact ENNReal.ofReal_le_ofReal h2
  have hne : C.Nonempty := ⟨_, (hin fun _ => base).1 (by simp)⟩
  obtain ⟨y, hyC, hy⟩ := hCc.exists_isMaxOn hne
    (f := fun y => ∑ x : τ × Finset ι, L.real {x} * ∑ i, y x (some i) * (metric x.1 i - m)) (by fun_prop)
  have hy1 : ∀ x, y x ∈ stdSimplex ℝ (Option ι) := fun x => hyC.1 x (mem_univ _)
  let f : τ → Finset ι → PMF (Option ι) := fun t A => PMF.ofFintype (fun a => ENNReal.ofReal (y (t, A) a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => (hy1 (t, A)).1 a, (hy1 (t, A)).2, ENNReal.ofReal_one])
  have hf : (fun (x : τ × Finset ι) a => (f x.1 x.2 a).toReal) = y := by
    ext x a
    simp only [f, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal ((hy1 x).1 a)
  refine ⟨f, ⟨by rw [hcost]; exact (hin f).2 (by rw [hf]; exact hyC), fun g hg => ?_⟩⟩
  rw [hcost] at hg
  have h1 := hy ((hin g).1 hg)
  rw [hprom, hprom]
  have h2 : ∀ x : τ × Finset ι, ∀ i, (f x.1 x.2 (some i)).toReal = y x (some i) := fun x i => congrFun (congrFun hf x) (some i)
  simp only [h2]
  exact h1

end Best

section Count

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Finset ι)] [DiscreteMeasurableSpace (Finset ι)]

/-- **Enough admissible answers.** If each answer is admissible with the chance `p`, and two at once with a chance of at most `p ^ 2`, at least half of the
expected number of the answers of `S` is admissible with a chance of at least `x / (x + 4)`, where `x` is this expected number. -/
public theorem admissible_ge {QA : Measure (Finset ι)} [IsProbabilityMeasure QA] {p : ℝ} (hp0 : 0 ≤ p)
    (hA : ∀ i, QA.real {A | i ∈ A} = p) (hA2 : ∀ i j, i ≠ j → QA.real {A | i ∈ A ∧ j ∈ A} ≤ p ^ 2) (S : Finset ι) :
    S.card * p / (S.card * p + 4) ≤ QA.real {A | S.card * p / 2 ≤ ((A ∩ S).card : ℝ)} := by
  set x : ℝ := S.card * p with hx
  have hx0 : 0 ≤ x := by positivity
  let N : Finset ι → ℝ := fun A => ((A ∩ S).card : ℝ)
  have hN : ∀ A, N A = ∑ i ∈ S, ({A | i ∈ A} : Set (Finset ι)).indicator (fun _ => (1 : ℝ)) A := by
    intro A
    simp only [N, indicator, mem_ofPred_eq]
    rw [Finset.sum_boole, Finset.inter_comm, ← Finset.filter_mem_eq_inter]
  have hE1 : ∫ A, N A ∂QA = x := by
    simp only [hN]
    rw [integral_finsetSum _ fun i _ => .of_finite]
    simp_rw [integral_indicator_const (1 : ℝ) (MeasurableSet.of_discrete), hA]
    simp [hx]
  have hE2 : ∫ A, N A ^ 2 ∂QA ≤ x + x ^ 2 := by
    have h1 : ∀ A, N A ^ 2 = ∑ i ∈ S, ∑ j ∈ S, ({A | i ∈ A ∧ j ∈ A} : Set (Finset ι)).indicator (fun _ => (1 : ℝ)) A := by
      intro A
      rw [hN, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [indicator, mem_ofPred_eq]
      by_cases h : i ∈ A <;> by_cases h' : j ∈ A <;> simp [h, h']
    simp only [h1]
    rw [integral_finsetSum _ fun i _ => .of_finite]
    have h2 : ∀ i ∈ S, ∫ A, ∑ j ∈ S, ({A | i ∈ A ∧ j ∈ A} : Set (Finset ι)).indicator (fun _ => (1 : ℝ)) A ∂QA ≤ p + x * p := by
      intro i hi
      rw [integral_finsetSum _ fun i _ => .of_finite]
      simp_rw [integral_indicator_const (1 : ℝ) (MeasurableSet.of_discrete), smul_eq_mul, mul_one]
      rw [← Finset.add_sum_erase _ _ hi]
      have h3 : ∑ j ∈ S.erase i, QA.real {A | i ∈ A ∧ j ∈ A} ≤ ∑ j ∈ S.erase i, p ^ 2 :=
        Finset.sum_le_sum fun j hj => hA2 i j (Finset.ne_of_mem_erase hj).symm
      have h4 : ∑ j ∈ S.erase i, p ^ 2 ≤ x * p := by
        calc _ ≤ ∑ j ∈ S, p ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => sq_nonneg _
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hx]; ring
      have h5 : QA.real {A | i ∈ A ∧ i ∈ A} = p := by simp only [and_self, hA]
      linarith
    calc _ ≤ ∑ i ∈ S, (p + x * p) := Finset.sum_le_sum h2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hx]; ring
  have hpt : ∀ A, 1 - (N A - (x + 2)) ^ 2 / (x / 2 + 2) ^ 2 ≤ ({A | x / 2 ≤ N A} : Set (Finset ι)).indicator (fun _ => (1 : ℝ)) A := by
    intro A
    by_cases h : x / 2 ≤ N A
    · rw [indicator_of_mem (by exact h)]
      have : 0 ≤ (N A - (x + 2)) ^ 2 / (x / 2 + 2) ^ 2 := by positivity
      linarith
    · rw [indicator_of_notMem (by exact h), sub_nonpos, one_le_div (by positivity)]
      push Not at h
      nlinarith
  have hint := integral_mono (μ := QA) (.of_finite) (.of_finite) hpt
  rw [integral_indicator_const _ (MeasurableSet.of_discrete), smul_eq_mul, mul_one, integral_sub (.of_finite) (.of_finite), integral_div] at hint
  have h6 : ∫ A, (N A - (x + 2)) ^ 2 ∂QA ≤ x + 4 := by
    have h7 : ∀ A, (N A - (x + 2)) ^ 2 = N A ^ 2 - 2 * (x + 2) * N A + (x + 2) ^ 2 := fun A => by ring
    simp only [h7]
    rw [integral_add (.of_finite) (.of_finite), integral_sub (.of_finite) (.of_finite), integral_const_mul, hE1]
    simp only [integral_const, probReal_univ, one_smul]
    nlinarith
  refine le_trans ?_ hint
  simp only [integral_const, probReal_univ, one_smul]
  have h8 : (∫ A, (N A - (x + 2)) ^ 2 ∂QA) / (x / 2 + 2) ^ 2 ≤ (x + 4) / (x / 2 + 2) ^ 2 := by gcongr
  have h9 : x / (x + 4) = 1 - (x + 4) / (x / 2 + 2) ^ 2 := by field_simp; ring
  linarith

end Count

end AISafetyAtlas.Goodhart.InformedPolicy

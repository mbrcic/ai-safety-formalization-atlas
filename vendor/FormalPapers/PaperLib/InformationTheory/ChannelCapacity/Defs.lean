module

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete memoryless channels, capacity, and block codes

Excerpt of PaperLib.InformationTheory.ChannelCapacity.Defs: channels and their joint and output
laws, mutual information, the single-letter capacity and its attainment, the `l1` distance of two
finite laws, memoryless extensions, block codes with their error probabilities, achievable rates,
and the capacity of the binary symmetric channel. Channel mixtures, the convexity results, the
total-variation distance of channels and the operational capacities are left out.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology

open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Discrete channels, joint and output laws, and channel mixtures -/

section ChannelLaws

variable {X Y : Type*}

/-- A discrete channel from input alphabet `X` to output alphabet `Y`, represented as a transition
kernel `X → PMF Y`. -/
abbrev DiscreteChannel (X Y : Type*) : Type _ := X → PMF Y

/-- Joint probability mass function `(p ⋉ W)(x, y) = p(x) W(y | x)` on `X × Y` induced by an input
distribution `p : PMF X` and a discrete channel `W : DiscreteChannel X Y`. -/
@[expose] def channelJointPMF (p : PMF X) (W : DiscreteChannel X Y) : PMF (X × Y) :=
  p.bind fun x ↦ (W x).map (Prod.mk x)

/-- Definitional unfolding of `channelJointPMF`. -/
lemma channelJointPMF_def (p : PMF X) (W : DiscreteChannel X Y) :
    channelJointPMF p W = p.bind fun x ↦ (W x).map (Prod.mk x) := by rfl

/-- Pointwise evaluation of `channelJointPMF p W` at `(x, y)` equals `p x * W x y`. -/
@[simp, grind =] theorem channelJointPMF_apply (p : PMF X) (W : DiscreteChannel X Y) (x : X)
    (y : Y) : channelJointPMF p W (x, y) = p x * W x y := by
  classical
  rw [channelJointPMF_def, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y] <;> [simp; (intro y' hy'; simp [hy'.symm])]
  · intro x' hx'; rw [PMF.map_apply, ENNReal.tsum_eq_zero.mpr fun y' ↦ by simp [hx'.symm], mul_zero]

/-- First coordinate marginal of `channelJointPMF p W` recovers the input distribution `p`. -/
@[simp, grind =] theorem map_fst_channelJointPMF (p : PMF X) (W : DiscreteChannel X Y) :
    (channelJointPMF p W).map Prod.fst = p := by
  rw [channelJointPMF_def, PMF.map_bind]
  have hrow : (fun x : X ↦ ((W x).map (Prod.mk x)).map Prod.fst) = PMF.pure := funext fun x ↦ by
    rw [PMF.map_comp, show Prod.fst ∘ Prod.mk x = Function.const Y x from rfl, PMF.map_const]
  rw [hrow, PMF.bind_pure]

/-- Output probability mass function `p W = p.bind W` on `Y` induced by input `p : PMF X` and
channel `W : DiscreteChannel X Y`. -/
@[expose] def channelOutputPMF (p : PMF X) (W : DiscreteChannel X Y) : PMF Y := p.bind W

/-- Definitional unfolding of `channelOutputPMF`. -/
lemma channelOutputPMF_def (p : PMF X) (W : DiscreteChannel X Y) :
    channelOutputPMF p W = p.bind W := by rfl

/-- Second coordinate marginal of `channelJointPMF p W` equals `channelOutputPMF p W`. -/
@[simp, grind =] theorem map_snd_channelJointPMF (p : PMF X) (W : DiscreteChannel X Y) :
    (channelJointPMF p W).map Prod.snd = channelOutputPMF p W := by
  rw [channelJointPMF_def, PMF.map_bind, channelOutputPMF_def]; congr 1; funext x
  rw [PMF.map_comp, show Prod.snd ∘ Prod.mk x = (id : Y → Y) from rfl, PMF.map_id]

/-- On a finite input alphabet `X`, `channelOutputPMF p W y = ∑ x : X, p x * W x y`. -/
theorem channelOutputPMF_apply_fintype [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    channelOutputPMF p W y = ∑ x : X, p x * W x y := by
  rw [channelOutputPMF_def, PMF.bind_apply, tsum_fintype]

/-- Real-valued finite-sum formula for `(channelOutputPMF p W y).toReal`. -/
theorem toReal_channelOutputPMF_apply [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    (channelOutputPMF p W y).toReal = ∑ x : X, (p x).toReal * (W x y).toReal := by
  rw [channelOutputPMF_apply_fintype,
    ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top y)]
  exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul

private lemma fst_toMeasure_channelJointPMF [MeasurableSpace X] [MeasurableSpace Y]
    (p : PMF X) (W : DiscreteChannel X Y) : (channelJointPMF p W).toMeasure.fst = p.toMeasure := by
  rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF]

private lemma snd_toMeasure_channelJointPMF [MeasurableSpace X] [MeasurableSpace Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    (channelJointPMF p W).toMeasure.snd = (channelOutputPMF p W).toMeasure := by
  rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_channelJointPMF]

end ChannelLaws

/-! ### Base-$2$ channel mutual information, bridges, bounds, concavity, and convexity -/

section MutualInfoGeometry

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Base-$2$ channel mutual information (in bits)
$I(p, W) = (H_{\mathbb{R}}(p W) - \sum_{x \in X} p(x) H_{\mathbb{R}}(W(\cdot \mid x))) / \log 2$
on finite alphabets `X` and `Y`. -/
@[expose] def channelMutualInfo (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  (pmfShannonEntropyReal (channelOutputPMF p W) -
    ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x)) / Real.log 2

/-- Definitional unfolding of `channelMutualInfo`. -/
lemma channelMutualInfo_def (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfo p W =
      (pmfShannonEntropyReal (channelOutputPMF p W) -
        ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x)) / Real.log 2 := by rfl

/-- Explicit base-$2$ log-ratio double-sum formula for `channelMutualInfo`:
$I(p, W) = \sum_{x \in X} \sum_{y \in Y} p(x) W(y \mid x) \log_2(W(y \mid x) / (p W)(y))$. -/
theorem channelMutualInfo_eq_sum (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfo p W =
      ∑ x : X, ∑ y : Y,
        (p x).toReal * (W x y).toReal *
          Real.logb 2 ((W x y).toReal / (channelOutputPMF p W y).toReal) := by
  have hterm : ∀ (x : X) (y : Y),
      (p x).toReal * (W x y).toReal *
          Real.logb 2 ((W x y).toReal / (channelOutputPMF p W y).toReal) =
        ((p x).toReal * (W x y).toReal * (-Real.log (channelOutputPMF p W y).toReal) -
          (p x).toReal * Real.negMulLog (W x y).toReal) / Real.log 2 := fun x y ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hp0 | hp_pos
    · simp [← hp0]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W x y)) with hw0 | hw_pos
    · simp [← hw0]
    have hq_pos : 0 < (channelOutputPMF p W y).toReal := by
      rw [toReal_channelOutputPMF_apply]
      exact lt_of_lt_of_le (mul_pos hp_pos hw_pos)
        (Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' y).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))
    rw [Real.logb, Real.log_div hw_pos.ne' hq_pos.ne', Real.negMulLog_def]; ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [channelMutualInfo_def]; congr 1
  have hout : (∑ x : X, ∑ y : Y,
      (p x).toReal * (W x y).toReal * (-Real.log (channelOutputPMF p W y).toReal)) =
      pmfShannonEntropyReal (channelOutputPMF p W) := by
    rw [Finset.sum_comm, pmfShannonEntropyReal_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, ← toReal_channelOutputPMF_apply, Real.negMulLog_def]; ring
  have hcond : (∑ x : X, ∑ y : Y, (p x).toReal * Real.negMulLog (W x y).toReal) =
      ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, ← pmfShannonEntropyReal_def]
  rw [hout, hcond]

/-- Joint Shannon entropy identity for `channelJointPMF p W`:
$H_{\mathbb{R}}(p \ltimes W) = H_{\mathbb{R}}(p) + \sum_{x \in X} p(x) H_{\mathbb{R}}(W x)$. -/
theorem pmfShannonEntropyReal_channelJointPMF (p : PMF X) (W : DiscreteChannel X Y) :
    pmfShannonEntropyReal (channelJointPMF p W) =
      pmfShannonEntropyReal p + ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  have hrow : ∀ x : X,
      (∑ y : Y, Real.negMulLog (channelJointPMF p W (x, y)).toReal) =
        Real.negMulLog (p x).toReal + (p x).toReal * pmfShannonEntropyReal (W x) := fun x ↦ by
    have hterm : ∀ y : Y, Real.negMulLog (channelJointPMF p W (x, y)).toReal =
        (W x y).toReal * Real.negMulLog (p x).toReal +
          (p x).toReal * Real.negMulLog (W x y).toReal := fun y ↦ by
      rw [channelJointPMF_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (W x).sum_toReal_eq_one, one_mul,
      ← Finset.mul_sum, ← pmfShannonEntropyReal_def]
  simp_rw [hrow, Finset.sum_add_distrib, ← pmfShannonEntropyReal_def]

/-- Bridge between measure-theoretic `mutualInfo` of `(channelJointPMF p W).toMeasure` and
base-$2$ `channelMutualInfo` on finite measurable singleton spaces. -/
theorem toReal_mutualInfo_channelJointPMF [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (p : PMF X) (W : DiscreteChannel X Y) :
    (mutualInfo (channelJointPMF p W).toMeasure).toReal / Real.log 2 = channelMutualInfo p W := by
  rw [toReal_mutualInfo_eq, fst_toMeasure_channelJointPMF, snd_toMeasure_channelJointPMF,
    shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
    pmfShannonEntropyReal_channelJointPMF, channelMutualInfo_def]
  congr 1; ring

/-- Base-$2$ channel mutual information is always nonnegative: `0 ≤ channelMutualInfo p W`. -/
theorem channelMutualInfo_nonneg (p : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ channelMutualInfo p W := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [← toReal_mutualInfo_channelJointPMF p W]
  exact div_nonneg ENNReal.toReal_nonneg log_two_pos.le

/-- Channel mutual information never exceeds the base-$2$ input entropy `pmfEntropyBase 2 p`. -/
theorem channelMutualInfo_le_pmfEntropyBase_two (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfo p W ≤ pmfEntropyBase 2 p := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let ρ := (channelJointPMF p W).toMeasure
  have hfst : ρ.fst = p.toMeasure := fst_toMeasure_channelJointPMF p W
  have hmi : (mutualInfo ρ).toReal ≤ pmfShannonEntropyReal p := by
    linarith [toReal_mutualInfo_eq ρ, shannonEntropyReal_eq_snd_add_condEntropyReal ρ,
      condEntropyReal_nonneg ρ, hfst ▸ shannonEntropyReal_toMeasure p]
  rw [← toReal_mutualInfo_channelJointPMF p W, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def]
  exact div_le_div_of_nonneg_right hmi log_two_pos.le

/-- Input-alphabet cardinality bound: `channelMutualInfo p W ≤ Real.logb 2 (Fintype.card X)`. -/
theorem channelMutualInfo_le_logb_card_left (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfo p W ≤ Real.logb 2 (Fintype.card X) := by
  refine (channelMutualInfo_le_pmfEntropyBase_two p W).trans ?_
  rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def, Real.logb]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card p) log_two_pos.le

end MutualInfoGeometry

/-! ### Single-letter information capacity and capacity-achieving input distributions -/

section InfoCapacityAndOptimizers

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Single-letter information capacity $C(W) = \sup_{p \in \mathrm{PMF}\,X} I(p, W)$ of a discrete
channel `W : DiscreteChannel X Y`. -/
@[expose] def infoCapacity (W : DiscreteChannel X Y) : ℝ :=
  sSup (Set.range fun p : PMF X ↦ channelMutualInfo p W)

/-- Definitional unfolding of `infoCapacity`. -/
lemma infoCapacity_def (W : DiscreteChannel X Y) :
    infoCapacity W = sSup (Set.range fun p : PMF X ↦ channelMutualInfo p W) := by rfl

/-- `Set.range (channelMutualInfo · W)` is bounded above by `Real.logb 2 (Fintype.card X)`. -/
theorem bddAbove_range_channelMutualInfo (W : DiscreteChannel X Y) :
    BddAbove (Set.range fun p : PMF X ↦ channelMutualInfo p W) :=
  ⟨Real.logb 2 (Fintype.card X), by
    rintro _ ⟨p, rfl⟩; exact channelMutualInfo_le_logb_card_left p W⟩

/-- Every input distribution `p` achieves at most `infoCapacity W`: `I(p, W) ≤ C(W)`. -/
theorem channelMutualInfo_le_infoCapacity (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfo p W ≤ infoCapacity W :=
  le_csSup (bddAbove_range_channelMutualInfo W) ⟨p, rfl⟩

/-- Information capacity on a nonempty finite input alphabet is nonnegative: `0 ≤ infoCapacity W`.
-/
theorem infoCapacity_nonneg [Nonempty X] (W : DiscreteChannel X Y) : 0 ≤ infoCapacity W :=
  (channelMutualInfo_nonneg (PMF.uniformFintype X) W).trans
    (channelMutualInfo_le_infoCapacity (PMF.uniformFintype X) W)

/-- Set $\mathcal{P}_{\mathrm{opt}}(W) = \{p \in \mathrm{PMF}\,X : I(p, W) = C(W)\}$ of
capacity-achieving input distributions for `W`. -/
@[expose] def optimalInputSet (W : DiscreteChannel X Y) : Set (PMF X) :=
  {p : PMF X | channelMutualInfo p W = infoCapacity W}

/-- Membership characterization for `optimalInputSet W`. -/
@[simp, grind =] theorem mem_optimalInputSet_iff {W : DiscreteChannel X Y} {p : PMF X} :
    p ∈ optimalInputSet W ↔ channelMutualInfo p W = infoCapacity W := by rfl

private lemma exists_pmf_forall_channelMutualInfo_le [Nonempty X] (W : DiscreteChannel X Y) :
    ∃ p₀ : PMF X, ∀ p : PMF X, channelMutualInfo p W ≤ channelMutualInfo p₀ W := by
  let Δ : Set (X → ℝ) := {w : X → ℝ | (∀ x, 0 ≤ w x) ∧ ∑ x : X, w x = 1}
  have hΔ_eq : Δ = (⋂ x : X, {w : X → ℝ | 0 ≤ w x}) ∩ {w : X → ℝ | ∑ x : X, w x = 1} := by
    ext w; simp [Δ]
  have hΔ_closed : IsClosed Δ := by
    rw [hΔ_eq]
    exact (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hΔ_sub : Δ ⊆ Set.Icc (0 : X → ℝ) 1 := fun w ⟨hw0, hw1⟩ ↦
    ⟨hw0, fun x ↦ (Finset.single_le_sum (fun x' _ ↦ hw0 x') (Finset.mem_univ x)).trans_eq hw1⟩
  have hΔ_comp : IsCompact Δ := isCompact_Icc.of_isClosed_subset hΔ_closed hΔ_sub
  let u₀ : X → ℝ := fun x ↦ (PMF.uniformFintype X x).toReal
  have hΔ_ne : Δ.Nonempty := ⟨u₀, fun _ ↦ ENNReal.toReal_nonneg,
    (PMF.uniformFintype X).sum_toReal_eq_one⟩
  let Φ : (X → ℝ) → ℝ := fun w ↦
    ((∑ y : Y, Real.negMulLog (∑ x : X, w x * (W x y).toReal)) -
      ∑ x : X, w x * pmfShannonEntropyReal (W x)) / Real.log 2
  have hΦ_cont : Continuous Φ := by dsimp [Φ]; fun_prop
  have hΦ_pmf : ∀ p : PMF X, Φ (fun x ↦ (p x).toReal) = channelMutualInfo p W := fun p ↦ by
    dsimp [Φ]; rw [channelMutualInfo_def, pmfShannonEntropyReal_def]
    simp_rw [← toReal_channelOutputPMF_apply]
  obtain ⟨w₀, ⟨hw₀_nn, hw₀_sum⟩, hw₀_max⟩ := hΔ_comp.exists_isMaxOn hΔ_ne hΦ_cont.continuousOn
  let p₀ : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal (w₀ x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hw₀_nn x, hw₀_sum, ENNReal.ofReal_one])
  have hp₀_toReal : (fun x ↦ (p₀ x).toReal) = w₀ := by
    funext x; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw₀_nn x)]
  refine ⟨p₀, fun p ↦ ?_⟩
  rw [← hΦ_pmf p, ← hΦ_pmf p₀, hp₀_toReal]
  exact hw₀_max ⟨fun _ ↦ ENNReal.toReal_nonneg, p.sum_toReal_eq_one⟩

/-- **Extreme-value attainment of channel capacity**: on a nonempty finite input alphabet `X`,
`infoCapacity W` is the greatest element of `Set.range (channelMutualInfo · W)`. -/
theorem isGreatest_range_channelMutualInfo [Nonempty X] (W : DiscreteChannel X Y) :
    IsGreatest (Set.range fun p : PMF X ↦ channelMutualInfo p W) (infoCapacity W) := by
  obtain ⟨p₀, hp₀⟩ := exists_pmf_forall_channelMutualInfo_le W
  have hgreat : IsGreatest (Set.range fun p : PMF X ↦ channelMutualInfo p W)
      (channelMutualInfo p₀ W) :=
    ⟨⟨p₀, rfl⟩, by rintro _ ⟨p, rfl⟩; exact hp₀ p⟩
  rwa [infoCapacity_def, hgreat.csSup_eq]

/-- **Nonemptiness of `optimalInputSet W`**: every discrete channel on a nonempty finite input
alphabet admits at least one capacity-achieving input distribution. -/
theorem optimalInputSet_nonempty [Nonempty X] (W : DiscreteChannel X Y) :
    (optimalInputSet W).Nonempty := by
  obtain ⟨p₀, hp₀⟩ := (isGreatest_range_channelMutualInfo W).1
  exact ⟨p₀, hp₀⟩

end InfoCapacityAndOptimizers

/-! ### Simplex $\ell_1$ distance and row-wise $\ell_1$ channel distance -/

section PmfL1Dist

variable {X : Type*} [Fintype X]

/-- Total-variation $\ell_1$ distance $d_1(p, q) = \sum_{x \in X} |p(x) - q(x)|$ on `PMF X`. -/
@[expose] def pmfL1Dist (p q : PMF X) : ℝ := ∑ x : X, |(p x).toReal - (q x).toReal|

/-- Definitional unfolding of `pmfL1Dist`. -/
lemma pmfL1Dist_def (p q : PMF X) :
    pmfL1Dist p q = ∑ x : X, |(p x).toReal - (q x).toReal| := by rfl

/-- `pmfL1Dist p p = 0`. -/
@[simp, grind =] theorem pmfL1Dist_self (p : PMF X) : pmfL1Dist p p = 0 := by simp [pmfL1Dist_def]

/-- Symmetry of `pmfL1Dist`. -/
theorem pmfL1Dist_comm (p q : PMF X) : pmfL1Dist p q = pmfL1Dist q p := by
  simp only [pmfL1Dist_def, abs_sub_comm]

/-- Nonnegativity of `pmfL1Dist`. -/
theorem pmfL1Dist_nonneg (p q : PMF X) : 0 ≤ pmfL1Dist p q :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Triangle inequality for `pmfL1Dist`. -/
theorem pmfL1Dist_triangle (p q r : PMF X) :
    pmfL1Dist p r ≤ pmfL1Dist p q + pmfL1Dist q r := by
  rw [pmfL1Dist_def, pmfL1Dist_def, pmfL1Dist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ ↦ abs_sub_le (p x).toReal (q x).toReal (r x).toReal

/-- Diameter bound `pmfL1Dist p q ≤ 2` on the probability simplex. -/
theorem pmfL1Dist_le_two (p q : PMF X) : pmfL1Dist p q ≤ 2 := by
  calc ∑ x : X, |(p x).toReal - (q x).toReal|
      ≤ ∑ x : X, ((p x).toReal + (q x).toReal) := Finset.sum_le_sum fun x _ ↦ by
        refine (abs_sub (p x).toReal (q x).toReal).trans_eq ?_
        rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
    _ = 2 := by rw [Finset.sum_add_distrib, p.sum_toReal_eq_one, q.sum_toReal_eq_one]; norm_num

/-- Identity of indiscernibles: `pmfL1Dist p q = 0 ↔ p = q`. -/
@[simp, grind =] theorem pmfL1Dist_eq_zero_iff {p q : PMF X} : pmfL1Dist p q = 0 ↔ p = q := by
  rw [pmfL1Dist_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  refine ⟨fun h ↦ PMF.ext fun x ↦ ?_, fun h ↦ by subst h; simp⟩
  have hx := sub_eq_zero.mp (abs_eq_zero.mp (h x (Finset.mem_univ x)))
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).mp hx

end PmfL1Dist

/-! ### Memoryless channel extensions, block codes, decoding errors, and operational capacities -/

section BlockCodesAndCapacities

variable {X Y : Type*}

/-- $n$-fold discrete memoryless channel extension $W^n : X^n \to \mathrm{PMF}(Y^n)$ mapping
each input word `x : Fin n → X` to `PMF.pi (fun i ↦ W (x i))`. -/
@[expose]

def dmcExtend (n : ℕ) (W : DiscreteChannel X Y) : DiscreteChannel (Fin n → X) (Fin n → Y) :=
  fun x ↦ PMF.pi (fun i ↦ W (x i))

/-- Evaluating `dmcExtend n W` at input word `x` yields `PMF.pi (fun i ↦ W (x i))`. -/
@[simp, grind =] theorem dmcExtend_apply (n : ℕ) (W : DiscreteChannel X Y) (x : Fin n → X) :
    dmcExtend n W x = PMF.pi (fun i ↦ W (x i)) := by rfl

/-- Deterministic `(n, M)` block code for a discrete channel from `X` to `Y`, consisting of an
encoder `Fin M → (Fin n → X)` and a decoder `(Fin n → Y) → Fin M`. -/
@[ext]
structure ChannelBlockCode (X Y : Type*) (n M : ℕ) where
  /-- Block encoder mapping each message index `m : Fin M` to a length-`n` input codeword. -/
  encoder : Fin M → (Fin n → X)
  /-- Block decoder mapping each received length-`n` output word to a message estimate. -/
  decoder : (Fin n → Y) → Fin M

section DecodingError

variable [Fintype Y] {n M : ℕ}

/-- Probability of block decoding error when message `m : Fin M` is transmitted using block code
`C` across `dmcExtend n W`. -/
@[expose]

def codeWordError (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M) (m : Fin M) : ℝ :=
  ∑ y : Fin n → Y, if C.decoder y ≠ m then (dmcExtend n W (C.encoder m) y).toReal else 0

/-- Definitional unfolding of `codeWordError`. -/
lemma codeWordError_def (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M) (m : Fin M) :
    codeWordError W C m =
      ∑ y : Fin n → Y, if C.decoder y ≠ m then (dmcExtend n W (C.encoder m) y).toReal else 0 := by
  rfl

/-- Every codeword decoding error probability is nonnegative. -/
theorem codeWordError_nonneg (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M) (m : Fin M) :
    0 ≤ codeWordError W C m :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Every codeword decoding error probability is at most `1`. -/
theorem codeWordError_le_one (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M) (m : Fin M) :
    codeWordError W C m ≤ 1 := by
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq (dmcExtend n W (C.encoder m)).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Uniform-message average block decoding error probability
`avgBlockError W C = (∑ m : Fin M, codeWordError W C m) / M`. -/
@[expose] def avgBlockError (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M) : ℝ :=
  (∑ m : Fin M, codeWordError W C m) / (M : ℝ)

/-- Definitional unfolding of `avgBlockError`. -/
lemma avgBlockError_def (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M) :
    avgBlockError W C = (∑ m : Fin M, codeWordError W C m) / (M : ℝ) := by rfl

/-- Worst-case maximum block decoding error probability
`maxBlockError W C = sSup (Set.range (codeWordError W C))`. -/
@[expose] def maxBlockError (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M) : ℝ :=
  sSup (Set.range fun m : Fin M ↦ codeWordError W C m)

/-- Definitional unfolding of `maxBlockError`. -/
lemma maxBlockError_def (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M) :
    maxBlockError W C = sSup (Set.range fun m : Fin M ↦ codeWordError W C m) := by rfl

private lemma bddAbove_range_codeWordError (W : DiscreteChannel X Y)
    (C : ChannelBlockCode X Y n M) : BddAbove (Set.range fun m : Fin M ↦ codeWordError W C m) :=
  ⟨1, by rintro _ ⟨m, rfl⟩; exact codeWordError_le_one W C m⟩

/-- Each codeword error `codeWordError W C m` is bounded above by `maxBlockError W C`. -/
theorem codeWordError_le_maxBlockError (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M)
    (m : Fin M) : codeWordError W C m ≤ maxBlockError W C :=
  le_csSup (bddAbove_range_codeWordError W C) ⟨m, rfl⟩

/-- When `0 < M`, `maxBlockError W C` is the greatest element of `Set.range (codeWordError W C)`. -/
theorem isGreatest_range_codeWordError (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M)
    (hM : 0 < M) :
    IsGreatest (Set.range fun m : Fin M ↦ codeWordError W C m) (maxBlockError W C) := by
  classical
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  let s : Finset ℝ := Finset.univ.image fun m : Fin M ↦ codeWordError W C m
  have hs_ne : s.Nonempty := Finset.univ_nonempty.image _
  have hcoe : (s : Set ℝ) = Set.range fun m : Fin M ↦ codeWordError W C m := by simp [s]
  have hgreat : IsGreatest (Set.range fun m : Fin M ↦ codeWordError W C m) (s.max' hs_ne) := by
    rw [← hcoe]; exact ⟨Finset.max'_mem s hs_ne, fun a ha ↦ Finset.le_max' s a ha⟩
  rwa [maxBlockError_def, hgreat.csSup_eq]

/-- Upper-bound characterization of `maxBlockError` when `0 < M`. -/
theorem maxBlockError_le_iff (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M)
    (hM : 0 < M) {ε : ℝ} : maxBlockError W C ≤ ε ↔ ∀ m : Fin M, codeWordError W C m ≤ ε := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [maxBlockError_def, csSup_le_iff (bddAbove_range_codeWordError W C) (Set.range_nonempty _),
    Set.forall_mem_range]

/-- When `0 < M`, `0 ≤ avgBlockError W C`. -/
theorem avgBlockError_nonneg (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M)
    (hM : 0 < M) : 0 ≤ avgBlockError W C := by
  rw [avgBlockError_def]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ codeWordError_nonneg W C m) (Nat.cast_pos.mpr hM).le

/-- When `0 < M`, `0 ≤ maxBlockError W C`. -/
theorem maxBlockError_nonneg (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M)
    (hM : 0 < M) : 0 ≤ maxBlockError W C := by
  obtain ⟨m, hm⟩ := (isGreatest_range_codeWordError W C hM).1
  rw [← hm]; exact codeWordError_nonneg W C m

/-- When `0 < M`, `avgBlockError W C ≤ maxBlockError W C`. -/
theorem avgBlockError_le_maxBlockError (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M)
    (hM : 0 < M) : avgBlockError W C ≤ maxBlockError W C := by
  rw [avgBlockError_def, div_le_iff₀ (Nat.cast_pos.mpr hM)]
  calc ∑ m : Fin M, codeWordError W C m
      ≤ ∑ _m : Fin M, maxBlockError W C :=
        Finset.sum_le_sum fun m _ ↦ codeWordError_le_maxBlockError W C m
    _ = maxBlockError W C * (M : ℝ) := by simp [mul_comm]

/-- When `0 < M`, `maxBlockError W C ≤ 1`. -/
theorem maxBlockError_le_one (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M)
    (hM : 0 < M) : maxBlockError W C ≤ 1 := by
  obtain ⟨m, hm⟩ := (isGreatest_range_codeWordError W C hM).1
  rw [← hm]; exact codeWordError_le_one W C m

end DecodingError

section AchievableRates

variable [Fintype Y]

/-- A communication rate `R ≥ 0` (in bits per channel use) is achievable under average block error
for `W` if there exist block codes `C n` of size `M n ≥ 1` (`n ≥ 1`) with `(log₂ (M n)) / n ≥ R`
and `avgBlockError W (C n) → 0` as `n → ∞`. -/
@[expose] def IsAchievableAvgRate (W : DiscreteChannel X Y) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n)),
    (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
      Filter.Tendsto (fun n ↦ avgBlockError W (C n)) Filter.atTop (nhds 0)

/-- A communication rate `R ≥ 0` (in bits per channel use) is achievable under maximum block error
for `W` if there exist block codes `C n` of size `M n ≥ 1` (`n ≥ 1`) with `(log₂ (M n)) / n ≥ R`
and `maxBlockError W (C n) → 0` as `n → ∞`. -/
@[expose] def IsAchievableMaxRate (W : DiscreteChannel X Y) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n)),
    (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
      Filter.Tendsto (fun n ↦ maxBlockError W (C n)) Filter.atTop (nhds 0)

/-- Every rate achievable under maximum block error is achievable under average block error. -/
theorem IsAchievableMaxRate.isAchievableAvgRate {W : DiscreteChannel X Y} {R : ℝ}
    (h : IsAchievableMaxRate W R) : IsAchievableAvgRate W R := by
  obtain ⟨hR0, M, C, hM, herr⟩ := h
  refine ⟨hR0, M, C, hM, squeeze_zero' ?_ ?_ herr⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn; exact avgBlockError_nonneg W (C n) (hM n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact avgBlockError_le_maxBlockError W (C n) (hM n hn).1

end AchievableRates

end BlockCodesAndCapacities

/-! ### Binary symmetric channel benchmark -/

section BinarySymmetricChannel

/-- Binary symmetric channel $\mathrm{BSC}(\varepsilon)$ on `Bool` for crossover probability
$\varepsilon \in [0, 1]$, keeping input `x` with probability $1 - \varepsilon$ and flipping `x`
with probability $\varepsilon$. -/
@[expose]

def binarySymmetricChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : DiscreteChannel Bool Bool :=
  fun x ↦ PMF.ofFintype
    (fun y : Bool ↦ ENNReal.ofReal (if y = x then 1 - ε else ε))
    (by cases x <;> simp [← ENNReal.ofReal_add, hε0, sub_nonneg.mpr hε1])

/-- Pointwise evaluation of `binarySymmetricChannel ε hε0 hε1 x y`. -/
@[simp, grind =]
theorem binarySymmetricChannel_apply (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : Bool) :
    binarySymmetricChannel ε hε0 hε1 x y = ENNReal.ofReal (if y = x then 1 - ε else ε) := by rfl

/-- Real-valued pointwise transition probability of `binarySymmetricChannel ε hε0 hε1`. -/
theorem toReal_binarySymmetricChannel_apply (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : Bool) :
    (binarySymmetricChannel ε hε0 hε1 x y).toReal = if y = x then 1 - ε else ε := by
  rw [binarySymmetricChannel_apply, ENNReal.toReal_ofReal]; split_ifs <;> linarith

/-- Every input symbol `x : Bool` of `binarySymmetricChannel ε hε0 hε1` has conditional output
Shannon entropy equal to `Real.log 2 * Real.qaryEntropyBase 2 ε`. -/
theorem pmfShannonEntropyReal_binarySymmetricChannel_apply (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : Bool) :
    pmfShannonEntropyReal (binarySymmetricChannel ε hε0 hε1 x) =
      Real.log 2 * Real.qaryEntropyBase 2 ε := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [pmfShannonEntropyReal_def, Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
    mul_div_cancel₀ _ hlog2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp_rw [toReal_binarySymmetricChannel_apply]
  cases x <;> simp [add_comm]

/-- For every input distribution `p : PMF Bool`,
`channelMutualInfo p (binarySymmetricChannel ε hε0 hε1) ≤ 1 - Real.qaryEntropyBase 2 ε`. -/
theorem channelMutualInfo_binarySymmetricChannel_le (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (p : PMF Bool) :
    channelMutualInfo p (binarySymmetricChannel ε hε0 hε1) ≤ 1 - Real.qaryEntropyBase 2 ε := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hout := pmfShannonEntropyReal_le_log_card
    (channelOutputPMF p (binarySymmetricChannel ε hε0 hε1))
  rw [Fintype.card_bool, Nat.cast_ofNat] at hout
  have hcond : (∑ x : Bool, (p x).toReal *
      pmfShannonEntropyReal (binarySymmetricChannel ε hε0 hε1 x)) =
      Real.log 2 * Real.qaryEntropyBase 2 ε := by
    simp_rw [pmfShannonEntropyReal_binarySymmetricChannel_apply, ← Finset.sum_mul,
      p.sum_toReal_eq_one, one_mul]
  rw [channelMutualInfo_def, hcond, sub_div, mul_div_cancel_left₀ _ hlog2.ne']
  linarith [(div_le_one hlog2).mpr hout]

/-- Uniform input `PMF.uniformFintype Bool` achieves mutual information
`1 - Real.qaryEntropyBase 2 ε` across `binarySymmetricChannel ε hε0 hε1`. -/
theorem channelMutualInfo_uniformFintype_binarySymmetricChannel (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    channelMutualInfo (PMF.uniformFintype Bool) (binarySymmetricChannel ε hε0 hε1) =
      1 - Real.qaryEntropyBase 2 ε := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hout_eq : channelOutputPMF (PMF.uniformFintype Bool) (binarySymmetricChannel ε hε0 hε1) =
      PMF.uniformFintype Bool := by
    ext y
    apply (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF _ _).apply_ne_top y)
      ((PMF.uniformFintype Bool).apply_ne_top y)).mp
    rw [toReal_channelOutputPMF_apply]
    simp_rw [toReal_binarySymmetricChannel_apply]
    cases y <;> simp <;> ring
  have hent_out : pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log 2 := by
    simpa [Fintype.card_bool] using
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl
  have hcond : (∑ x : Bool, (PMF.uniformFintype Bool x).toReal *
      pmfShannonEntropyReal (binarySymmetricChannel ε hε0 hε1 x)) =
      Real.log 2 * Real.qaryEntropyBase 2 ε := by
    simp_rw [pmfShannonEntropyReal_binarySymmetricChannel_apply, ← Finset.sum_mul,
      (PMF.uniformFintype Bool).sum_toReal_eq_one, one_mul]
  rw [channelMutualInfo_def, hout_eq, hent_out, hcond, sub_div, div_self hlog2.ne',
    mul_div_cancel_left₀ _ hlog2.ne']

/-- **Information capacity of the binary symmetric channel**:
$C(\mathrm{BSC}(\varepsilon)) = 1 - H_2(\varepsilon)$ for every $\varepsilon \in [0, 1]$. -/
theorem infoCapacity_binarySymmetricChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    infoCapacity (binarySymmetricChannel ε hε0 hε1) = 1 - Real.qaryEntropyBase 2 ε := by
  refine le_antisymm ?_ ?_
  · rw [infoCapacity_def]
    exact csSup_le ⟨_, ⟨PMF.uniformFintype Bool, rfl⟩⟩
      fun _ ⟨p, hp⟩ ↦ hp ▸ channelMutualInfo_binarySymmetricChannel_le ε hε0 hε1 p
  · rw [← channelMutualInfo_uniformFintype_binarySymmetricChannel ε hε0 hε1]
    exact channelMutualInfo_le_infoCapacity (PMF.uniformFintype Bool) _

end BinarySymmetricChannel

end InformationTheory

end

module

public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem

import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Channels with state, and the binary channel composition

Excerpt of PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms: channels whose state is
revealed or averaged out, with the comparison of their capacities, and the crossover probability
of two binary symmetric channels in series. The erasure channel and the asymmetric binary channel
are left out.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal

open Set

namespace InformationTheory

/-! ### Output-erasure concatenation and input-dependent erasures -/

section ErasureChannel

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma infoCapacity_eq_zero_of_isEmpty {X Y : Type*} [Fintype X] [Fintype Y] [IsEmpty X]
    (W : DiscreteChannel X Y) : infoCapacity W = 0 := by
  have hemp : (Set.range fun p : PMF X ↦ channelMutualInfo p W) = ∅ := by
    ext r; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    intro p; exact isEmptyElim p.support_nonempty.some
  rw [infoCapacity_def, hemp, Real.sSup_empty]

end ErasureChannel

/-! ### Discrete channels with receiver side information / channel state -/

section StateChannels

/-- State-aware discrete channel $W_{\mathrm{SI}} : X \to \mathrm{PMF}(Y \times S)$ pairing the
channel output with a random state $S \sim p_S$ observed at the receiver. -/
def stateAwareChannel {X Y S : Type*} (pS : PMF S) (W : S → DiscreteChannel X Y) :
    DiscreteChannel X (Y × S) :=
  fun x ↦ pS.bind fun s ↦ (W s x).map fun y ↦ (y, s)

/-- Definitional unfolding of `stateAwareChannel`. -/
lemma stateAwareChannel_def {X Y S : Type*} (pS : PMF S) (W : S → DiscreteChannel X Y) :
    stateAwareChannel pS W = fun x ↦ pS.bind fun s ↦ (W s x).map fun y ↦ (y, s) := rfl

/-- Pointwise evaluation of `stateAwareChannel pS W x` at `(y, s)` equals `pS s * W s x y`. -/
@[simp, grind =]
theorem stateAwareChannel_apply {X Y S : Type*} (pS : PMF S) (W : S → DiscreteChannel X Y)
    (x : X) (y : Y) (s : S) :
    stateAwareChannel pS W x (y, s) = pS s * W s x y := by
  classical
  rw [stateAwareChannel_def, PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.map_apply, tsum_eq_single y] <;> [simp; (intro y' hy'; simp [hy'.symm])]
  · intro s' hs'; rw [PMF.map_apply, ENNReal.tsum_eq_zero.mpr fun y' ↦ by simp [hs'.symm], mul_zero]

/-- State-averaged (marginal) discrete channel $\overline{W}(x) = \sum_{s} p_S(s) W_s(x)$ when the
channel state $S \sim p_S$ is unobserved at both transmitter and receiver. -/
def marginalStateChannel {X Y S : Type*} (pS : PMF S) (W : S → DiscreteChannel X Y) :
    DiscreteChannel X Y := fun x ↦ pS.bind fun s ↦ W s x

/-- Definitional unfolding of `marginalStateChannel`. -/
lemma marginalStateChannel_def {X Y S : Type*} (pS : PMF S) (W : S → DiscreteChannel X Y) :
    marginalStateChannel pS W = fun x ↦ pS.bind fun s ↦ W s x := rfl

/-- Finite-sum formula for `marginalStateChannel pS W x y` on a finite state space `S`. -/
theorem marginalStateChannel_apply_fintype {X Y S : Type*} [Fintype S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (x : X) (y : Y) :
    marginalStateChannel pS W x y = ∑ s : S, pS s * W s x y := by
  rw [marginalStateChannel_def, PMF.bind_apply, tsum_fintype]

/-- Projecting out the receiver state from `stateAwareChannel pS W x` recovers
`marginalStateChannel pS W x`. -/
@[simp, grind =]
theorem map_fst_stateAwareChannel {X Y S : Type*} (pS : PMF S) (W : S → DiscreteChannel X Y)
    (x : X) : (stateAwareChannel pS W x).map Prod.fst = marginalStateChannel pS W x := by
  rw [stateAwareChannel_def, marginalStateChannel_def, PMF.map_bind]
  congr 1; funext s
  rw [PMF.map_comp, show Prod.fst ∘ (fun y : Y ↦ (y, s)) = (id : Y → Y) from rfl, PMF.map_id]

private lemma pmfShannonEntropyReal_statePair {Y S : Type*} [Fintype Y] [Fintype S] (pS : PMF S)
    (q : S → PMF Y) (μ : PMF (Y × S)) (hμ : ∀ y s, μ (y, s) = pS s * q s y) :
    pmfShannonEntropyReal μ =
      pmfShannonEntropyReal pS + ∑ s : S, (pS s).toReal * pmfShannonEntropyReal (q s) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
  have hrow : ∀ s : S,
      (∑ y : Y, Real.negMulLog (μ (y, s)).toReal) =
        Real.negMulLog (pS s).toReal + (pS s).toReal * pmfShannonEntropyReal (q s) := fun s ↦ by
    have hterm : ∀ y : Y, Real.negMulLog (μ (y, s)).toReal =
        (q s y).toReal * Real.negMulLog (pS s).toReal +
          (pS s).toReal * Real.negMulLog (q s y).toReal := fun y ↦ by
      rw [hμ y s, ENNReal.toReal_mul, Real.negMulLog_mul]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (q s).sum_toReal_eq_one, one_mul,
      ← Finset.mul_sum, ← pmfShannonEntropyReal_def]
  simp_rw [hrow, Finset.sum_add_distrib, ← pmfShannonEntropyReal_def]

/-- **Mutual information with receiver side information**:
$I(p, W_{\mathrm{SI}}) = \sum_{s \in S} p_S(s)\, I(p, W_s)$. -/
theorem channelMutualInfo_stateAwareChannel {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (p : PMF X) (pS : PMF S) (W : S → DiscreteChannel X Y) :
    channelMutualInfo p (stateAwareChannel pS W) =
      ∑ s : S, (pS s).toReal * channelMutualInfo p (W s) := by
  have hout : pmfShannonEntropyReal (channelOutputPMF p (stateAwareChannel pS W)) =
      pmfShannonEntropyReal pS +
        ∑ s : S, (pS s).toReal * pmfShannonEntropyReal (channelOutputPMF p (W s)) :=
    pmfShannonEntropyReal_statePair pS (fun s ↦ channelOutputPMF p (W s)) _ fun y s ↦ by
      rw [channelOutputPMF_apply_fintype, channelOutputPMF_apply_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [stateAwareChannel_apply]; ring
  have hcond : (∑ x : X, (p x).toReal * pmfShannonEntropyReal (stateAwareChannel pS W x)) =
      pmfShannonEntropyReal pS +
        ∑ s : S, (pS s).toReal * ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W s x) := by
    have hrow : ∀ x : X, pmfShannonEntropyReal (stateAwareChannel pS W x) =
        pmfShannonEntropyReal pS + ∑ s : S, (pS s).toReal * pmfShannonEntropyReal (W s x) :=
      fun x ↦ pmfShannonEntropyReal_statePair pS (fun s ↦ W s x) _ (stateAwareChannel_apply pS W x)
    simp_rw [hrow, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [channelMutualInfo_def, hout, hcond]
  have hsum : (∑ s : S, (pS s).toReal * channelMutualInfo p (W s)) =
      ((∑ s : S, (pS s).toReal * pmfShannonEntropyReal (channelOutputPMF p (W s))) -
        ∑ s : S, (pS s).toReal * ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W s x)) /
        Real.log 2 := by
    simp_rw [channelMutualInfo_def, ← mul_div_assoc, ← Finset.sum_div, mul_sub,
      Finset.sum_sub_distrib]
  rw [hsum]; ring

/-- **Receiver side-information data-processing inequality**: availability of the channel state $S$
at the receiver cannot decrease mutual information:
$I(p, \overline{W}) \le I(p, W_{\mathrm{SI}})$. -/
theorem channelMutualInfo_marginalStateChannel_le {X Y S : Type*} [Fintype X] [Fintype Y]
    [Fintype S] (p : PMF X) (pS : PMF S) (W : S → DiscreteChannel X Y) :
    channelMutualInfo p (marginalStateChannel pS W) ≤
      channelMutualInfo p (stateAwareChannel pS W) := by
  have heq : marginalStateChannel pS W = fun x ↦ (stateAwareChannel pS W x).map Prod.fst :=
    funext fun x ↦ (map_fst_stateAwareChannel pS W x).symm
  rw [heq]; exact channelMutualInfo_map_le p (stateAwareChannel pS W) Prod.fst

/-- Availability of the channel state $S$ at the receiver cannot decrease information capacity:
$C(\overline{W}) \le C(W_{\mathrm{SI}})$. -/
theorem infoCapacity_marginalStateChannel_le {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (pS : PMF S) (W : S → DiscreteChannel X Y) :
    infoCapacity (marginalStateChannel pS W) ≤ infoCapacity (stateAwareChannel pS W) := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp [infoCapacity_eq_zero_of_isEmpty]
  · obtain ⟨p₀, hp₀⟩ := optimalInputSet_nonempty (marginalStateChannel pS W)
    rw [mem_optimalInputSet_iff] at hp₀; rw [← hp₀]
    exact (channelMutualInfo_marginalStateChannel_le p₀ pS W).trans
      (channelMutualInfo_le_infoCapacity p₀ (stateAwareChannel pS W))

/-- State-aware information capacity is bounded above by the state-averaged capacity:
$C(W_{\mathrm{SI}}) \le \sum_{s \in S} p_S(s)\, C(W_s)$. -/
theorem infoCapacity_stateAwareChannel_le {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (pS : PMF S) (W : S → DiscreteChannel X Y) :
    infoCapacity (stateAwareChannel pS W) ≤ ∑ s : S, (pS s).toReal * infoCapacity (W s) := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp [infoCapacity_eq_zero_of_isEmpty]
  · obtain ⟨p₀, hp₀⟩ := optimalInputSet_nonempty (stateAwareChannel pS W)
    rw [mem_optimalInputSet_iff] at hp₀; rw [← hp₀, channelMutualInfo_stateAwareChannel]
    exact Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (channelMutualInfo_le_infoCapacity p₀ (W s)) ENNReal.toReal_nonneg

end StateChannels

/-! ### Binary asymmetric channels, binary convolution, and state-varying BSC mixtures -/

section BinaryAsymmetricAndStateBSC

/-- Binary convolution $p \star \alpha = p(1 - \alpha) + (1 - p)\alpha$ of Bernoulli parameters
`p` and `α`. -/
def bitXorProb (p α : ℝ) : ℝ := p * (1 - α) + (1 - p) * α

/-- Definitional unfolding of `bitXorProb`. -/
lemma bitXorProb_def (p α : ℝ) : bitXorProb p α = p * (1 - α) + (1 - p) * α := rfl

/-- Nonnegativity of `bitXorProb p α` for `p, α ∈ [0, 1]`. -/
theorem bitXorProb_nonneg {p α : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ bitXorProb p α := by rw [bitXorProb_def]; nlinarith

/-- Unit upper bound `bitXorProb p α ≤ 1` for `p, α ∈ [0, 1]`. -/
theorem bitXorProb_le_one {p α : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    bitXorProb p α ≤ 1 := by rw [bitXorProb_def]; nlinarith

end BinaryAsymmetricAndStateBSC

end InformationTheory

end

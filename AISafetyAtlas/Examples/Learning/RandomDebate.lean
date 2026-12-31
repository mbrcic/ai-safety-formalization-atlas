module

public import AISafetyAtlas.Learning.RandomDebate
public import AISafetyAtlas.Examples.Learning.SignSeries
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.UnitInterval

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-!
# Examples: bets with two outcomes

Independent bets, each won with chance `p`.

* `debate_of_bets` -- **every pair of values `0 < v < u` occurs in E.3**: a won bet pays `u`, a lost one costs `v`, and the chance is the one for which the mean is zero.
* `print_random_debate` -- print's terms: `2` with chance `1/3` and `-1` with chance `2/3`, for `s = 3/4`.
* `short_debate` -- a debate about three terms.
* `fair_bets_sum` -- E.2: the sum of fair signs over `x^(3/4)` is finite almost surely, and its mean square is `Σ 1 / x^(3/2)`.
* `position_of_wins` -- the `k`-th won bet is at about `k / p`. The outcomes are not numbers here.
* `harmonic_signs` -- the harmonic series with fair signs converges almost surely. Its exponent `s = 1` is outside E.3.
-/

namespace AISafetyAtlas.Examples.Learning.RandomDebate

open MeasureTheory ProbabilityTheory Filter Topology Finset AISafetyAtlas.Learning.HeuristicArguments

/-- One bet, won with chance `p`. -/
@[expose] public noncomputable def bet (p : unitInterval) : Measure Bool := ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

public instance (p : unitInterval) : IsProbabilityMeasure (bet p) :=
  ⟨by simp [bet, ← ENNReal.ofReal_add p.2.1 (sub_nonneg.2 p.2.2)]⟩

/-- Independent bets. -/
@[expose] public noncomputable def bets (p : unitInterval) : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => bet p

public instance (p : unitInterval) : IsProbabilityMeasure (bets p) := by unfold bets; infer_instance

/-- What bet `x` pays. -/
@[expose] public def pay (u v : ℝ) (x : ℕ) (ω : ℕ → Bool) : ℝ := if ω x then u else -v

private theorem law (p : unitInterval) (x : ℕ) : MeasurePreserving (fun ω : ℕ → Bool => ω x) (bets p) (bet p) := measurePreserving_eval_infinitePi (fun _ : ℕ => bet p) x

private theorem ident (p : unitInterval) (x : ℕ) : IdentDistrib (fun ω : ℕ → Bool => ω x) (fun ω : ℕ → Bool => ω 0) (bets p) (bets p) :=
  ⟨(law p x).measurable.aemeasurable, (law p 0).measurable.aemeasurable, by rw [(law p x).map_eq, (law p 0).map_eq]⟩

private theorem mean (p : unitInterval) (g : Bool → ℝ) : ∫ ω, g (ω 0) ∂bets p = p * g true + (1 - p) * g false := by
  rw [← integral_map (φ := fun ω : ℕ → Bool => ω 0) (law p 0).measurable.aemeasurable (measurable_of_finite g).aestronglyMeasurable, (law p 0).map_eq, bet,
    integral_add_measure (Integrable.smul_measure .of_finite ENNReal.ofReal_ne_top) (Integrable.smul_measure .of_finite ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal p.2.1, ENNReal.toReal_ofReal (sub_nonneg.2 p.2.2)]
  simp

/-- **Every pair of values.** For `0 < v < u` let the chance of `u` be `v / (u + v)`, so that the mean is zero. Almost surely the sum of the terms over `x^s` converges, and the debate drives the estimate to `+∞`. -/
public theorem debate_of_bets {u v s : ℝ} (hv : 0 < v) (hvu : v < u) (hs : 1 / 2 < s) (hs1 : s < 1) (p : unitInterval) (hp : (p : ℝ) = v / (u + v)) :
    ∀ᵐ ω ∂bets p, (∃ l, Tendsto (fun n => ∑ x ∈ range n, pay u v x ω / ((x : ℝ) + 1) ^ s) atTop (𝓝 l)) ∧
      (∀ N, debateValue (fun x => pay u v x ω / ((x : ℝ) + 1) ^ s) N ∅ = ∑ i ∈ range N, (pay u v (Nat.nth (fun x => pay u v x ω = u) i) ω / ((Nat.nth (fun x => pay u v x ω = u) i : ℝ) + 1) ^ s +
        pay u v (Nat.nth (fun x => pay u v x ω = -v) i) ω / ((Nat.nth (fun x => pay u v x ω = -v) i : ℝ) + 1) ^ s)) ∧
      Tendsto (fun N => debateValue (fun x => pay u v x ω / ((x : ℝ) + 1) ^ s) N ∅) atTop atTop := by
  have m : Measurable fun b : Bool => if b then u else -v := measurable_of_finite _
  refine AISafetyAtlas.Learning.HeuristicArguments.random_debate (fun x => m.comp (measurable_pi_apply x)) (iIndepFun_infinitePi (P := fun _ : ℕ => bet p) (X := fun _ (b : Bool) => if b then u else -v) fun _ => m)
    (fun x => (ident p x).comp m) ?_ (.of_forall fun ω => ?_) hv hvu hs hs1
  · change ∫ ω, (fun b : Bool => if b then u else -v) (ω 0) ∂bets p = 0
    have : u + v ≠ 0 := by linarith
    rw [mean p fun b => if b then u else -v, hp]; simp; field_simp; ring
  · unfold pay; cases ω 0 <;> simp

/-- **Print's terms**: `2` with chance `1/3` and `-1` with chance `2/3`, with the exponent `3/4`. -/
public theorem print_random_debate (p : unitInterval) (hp : (p : ℝ) = 1 / 3) :
    ∀ᵐ ω ∂bets p, (∃ l, Tendsto (fun n => ∑ x ∈ range n, pay 2 1 x ω / ((x : ℝ) + 1) ^ (3 / 4 : ℝ)) atTop (𝓝 l)) ∧
      (∀ N, debateValue (fun x => pay 2 1 x ω / ((x : ℝ) + 1) ^ (3 / 4 : ℝ)) N ∅ = ∑ i ∈ range N, (pay 2 1 (Nat.nth (fun x => pay 2 1 x ω = 2) i) ω / ((Nat.nth (fun x => pay 2 1 x ω = 2) i : ℝ) + 1) ^ (3 / 4 : ℝ) +
        pay 2 1 (Nat.nth (fun x => pay 2 1 x ω = -1) i) ω / ((Nat.nth (fun x => pay 2 1 x ω = -1) i : ℝ) + 1) ^ (3 / 4 : ℝ))) ∧
      Tendsto (fun N => debateValue (fun x => pay 2 1 x ω / ((x : ℝ) + 1) ^ (3 / 4 : ℝ)) N ∅) atTop atTop :=
  AISafetyAtlas.Examples.Learning.RandomDebate.debate_of_bets one_pos one_lt_two (by norm_num) (by norm_num) p (by rw [hp]; norm_num)

/-- **A debate about three terms** `5, 1, -2`, with terms equal to `0` after them. With two rounds the estimate ends at `5 + 1 - 2 = 4`, and more rounds change nothing. -/
public theorem short_debate : debateValue (fun x : ℕ => if x = 0 then (5 : ℝ) else if x = 1 then 1 else if x = 2 then -2 else 0) 2 ∅ = 4 := by
  rw [AISafetyAtlas.Learning.HeuristicArguments.debateValue_eq (p := fun i => if i < 2 then i else i + 1) (m := fun i => i + 2) (fun i j h => by simp only at h; split_ifs at h <;> omega) (add_left_injective 2)
    (fun i j h => ?_) (fun i j h => ?_) (fun i => ?_) (fun i => ?_) (fun x hx => ?_) (fun x hx => ?_)]
  · simp [sum_range_succ]; norm_num
  · rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all
  · rcases i with _ | i <;> rcases j with _ | j <;> simp_all
  · rcases i with _ | _ | i <;> simp
  · rcases i with _ | i <;> simp
  · rcases x with _ | _ | _ | x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · norm_num at hx
    · simp at hx
  · rcases x with _ | _ | _ | x
    · norm_num at hx
    · norm_num at hx
    · exact ⟨0, rfl⟩
    · simp at hx

/-- **E.2 for fair signs with the exponent `3/4`**: the sum is finite almost surely, and its mean square is `Σ 1 / x^(3/2)`. -/
public theorem fair_bets_sum (p : unitInterval) (hp : (p : ℝ) = 1 / 2) :
    ∃ X : (ℕ → Bool) → ℝ, MemLp X 2 (bets p) ∧ (∀ᵐ ω ∂bets p, Tendsto (fun N => ∑ x ∈ range N, pay 1 1 x ω / ((x : ℝ) + 1) ^ (3 / 4 : ℝ)) atTop (𝓝 (X ω))) ∧
      ∫ ω, X ω ^ 2 ∂bets p = ∑' x : ℕ, 1 / ((x : ℝ) + 1) ^ (2 * (3 / 4 : ℝ)) := by
  have m : Measurable fun b : Bool => if b then (1 : ℝ) else -1 := measurable_of_finite _
  have one (x : ℕ) (ω : ℕ → Bool) : pay 1 1 x ω ^ 2 = 1 := by unfold pay; split_ifs <;> norm_num
  have mx (x : ℕ) : Measurable (pay 1 1 x) := m.comp (measurable_pi_apply x)
  refine AISafetyAtlas.Learning.HeuristicArguments.exists_sum_mean_square mx (fun x => ?_) (iIndepFun_infinitePi (P := fun _ : ℕ => bet p) (X := fun _ (b : Bool) => if b then (1 : ℝ) else -1) fun _ => m) (fun x => ?_) (fun x => ?_) (by norm_num)
  · refine (memLp_two_iff_integrable_sq (mx x).aestronglyMeasurable).2 ?_
    simp only [one]; exact integrable_const _
  · refine ((ident p x).comp m).integral_eq.trans ?_
    change ∫ ω, (fun b : Bool => if b then (1 : ℝ) else -1) (ω 0) ∂bets p = 0
    rw [mean p fun b => if b then (1 : ℝ) else -1, hp]; simp; ring
  · simp [one]

/-- **The `k`-th won bet is at about `k / p`**, almost surely. -/
public theorem position_of_wins (p : unitInterval) (hp : 0 < (p : ℝ)) :
    ∀ᵐ ω ∂bets p, {x | ω x = true}.Infinite ∧ Tendsto (fun k : ℕ => ((Nat.nth (fun x => ω x = true) k : ℝ) + 1) / (k + 1)) atTop (𝓝 (1 / p)) := by
  have c : (bets p).real ((fun ω : ℕ → Bool => ω 0) ⁻¹' {true}) = p := by
    rw [Measure.real, (law p 0).measure_preimage (measurableSet_singleton _).nullMeasurableSet]
    simp [bet, ENNReal.toReal_ofReal p.2.1]
  have := AISafetyAtlas.Learning.HeuristicArguments.ae_tendsto_nth (μ := bets p) (f := fun x (ω : ℕ → Bool) => ω x) (B := {true})
    (fun i j ne => (iIndepFun_infinitePi (P := fun _ : ℕ => bet p) (X := fun _ (b : Bool) => b) fun _ => measurable_id).indepFun ne) (ident p) (measurableSet_singleton _) (by rw [c]; exact hp)
  rw [c] at this
  simpa only [Set.mem_singleton_iff] using this

/-- **The harmonic series with fair signs converges almost surely.** -/
public theorem harmonic_signs (p : unitInterval) (hp : (p : ℝ) = 1 / 2) : ∀ᵐ ω ∂bets p, ∃ l, Tendsto (fun n => ∑ x ∈ range n, pay 1 1 x ω / ((x : ℝ) + 1)) atTop (𝓝 l) := by
  have m (x : ℕ) : Measurable fun b : Bool => (if b then (1 : ℝ) else -1) / ((x : ℝ) + 1) := measurable_of_finite _
  have m0 (x : ℕ) : Measurable fun ω : ℕ → Bool => pay 1 1 x ω / ((x : ℝ) + 1) := (m x).comp (measurable_pi_apply x)
  have sq (x : ℕ) (ω : ℕ → Bool) : (pay 1 1 x ω / ((x : ℝ) + 1)) ^ 2 = 1 / ((x : ℝ) + 1) ^ 2 := by unfold pay; split_ifs <;> rw [div_pow] <;> norm_num
  refine AISafetyAtlas.Learning.HeuristicArguments.ae_exists_tendsto_sum m0 (fun x => ?_) (iIndepFun_infinitePi (P := fun _ : ℕ => bet p) (X := fun x (b : Bool) => (if b then (1 : ℝ) else -1) / ((x : ℝ) + 1)) m) (fun x => ?_) ?_
  · refine (memLp_two_iff_integrable_sq (m0 x).aestronglyMeasurable).2 ?_
    simp only [sq]; exact integrable_const _
  · have := ((ident p x).comp (m x)).integral_eq
    refine this.trans ?_
    change ∫ ω, (fun b : Bool => (if b then (1 : ℝ) else -1) / ((x : ℝ) + 1)) (ω 0) ∂bets p = 0
    rw [mean p fun b => (if b then (1 : ℝ) else -1) / ((x : ℝ) + 1), hp]; simp; ring
  · simp only [sq, integral_const, probReal_univ, one_smul]
    exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)

end AISafetyAtlas.Examples.Learning.RandomDebate

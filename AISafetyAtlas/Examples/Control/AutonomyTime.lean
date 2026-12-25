module

public import AISafetyAtlas.Control.AutonomyTime
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.InfinitePi

/-!
# Gaussian noise, a sudden failure, and a jackpot

* `gaussian`: the buffer loses an independent Gaussian amount with mean `δ` in every step. The
  expected time to the end is at least `b / δ`, whatever the variance.
* `crash`: the buffer is `a n` while the run lasts; in each step the run fails with probability `p`,
  and the buffer drops to `-c`. The expected time to the end is `1 / p` (`lintegral_crash`). With a
  constant buffer `b` the upper bound is attained for every overshoot `c` (`crash_upper`), and with
  no overshoot the lower bound and the bound on an early end are attained as well (`crash_lower`,
  `crash_early`).
* `jackpot`: the average loss is `δ` in every step, but the buffer of the surviving runs doubles. The
  expected time to the end is `2`, however small `δ` is, so the lower bound fails without its
  condition on the size of a step (`jackpot_lt`).
* `twoStarts`: the bounds hold separately for each starting buffer (`twoStarts_time`).
* `coin`: independent losses of `0` or `1` give a two-sided bound (`coin_time`).
-/

open MeasureTheory ProbabilityTheory Set Measure
open scoped ENNReal

namespace AISafetyAtlas.Examples.Control.AutonomyTime

open AISafetyAtlas.Control.AutonomyTime

/-! ### Gaussian noise -/

/-- Independent Gaussian losses with mean `δ` and variance `v`: at least `b / δ` steps on average. -/
public theorem gaussian (b : ℝ) {δ : ℝ} (hδ : 0 < δ) (v : NNReal) :
    ENNReal.ofReal (b / δ) ≤ ∫⁻ ω, (autonomyTime (drain b fun n (ω : ℕ → ℝ) => ω n) ω : ℝ≥0∞)
      ∂(infinitePi fun _ : ℕ => gaussianReal δ v) := by
  have hp := measurePreserving_eval_infinitePi fun _ : ℕ => gaussianReal δ v
  have hint : Integrable (fun x : ℝ => x) (gaussianReal δ v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  refine div_le_lintegral_autonomyTime_drain (c := ∫ x, |x| ∂(gaussianReal δ v))
    (fun n => measurable_pi_apply n) (fun n => (hp n).integrable_comp_of_integrable hint)
    (iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) fun _ => measurable_id) hδ (fun n => ?_)
    fun n => ?_
  · have := integral_map (μ := infinitePi fun _ : ℕ => gaussianReal δ v)
      (hp n).measurable.aemeasurable (f := fun x : ℝ => x)
      (by fun_prop)
    rw [(hp n).map_eq, integral_id_gaussianReal] at this
    exact this.symm.le
  · have := integral_map (μ := infinitePi fun _ : ℕ => gaussianReal δ v)
      (hp n).measurable.aemeasurable (f := fun x : ℝ => |x|)
      (by fun_prop)
    rw [(hp n).map_eq] at this
    exact this.symm.le

/-! ### A sudden failure -/

/-- The buffer is `a n` while the run lasts and `-c` once it has failed; `ω` is the last step the run
survives. -/
@[expose] public def crash (a : ℕ → ℝ) (c : ℝ) (n ω : ℕ) : ℝ := if n ≤ ω then a n else -c

variable {p : unitInterval} {a : ℕ → ℝ} {c : ℝ}

private theorem crash_eq (n : ℕ) :
    crash a c n = fun ω => {ω | n ≤ ω}.indicator (fun _ => a n + c) ω - c := by
  ext ω
  by_cases h : n ≤ ω <;> simp [crash, h]

private theorem integrable_crash (n : ℕ) : Integrable (crash a c n) (geometricMeasure p) := by
  rw [crash_eq]
  exact ((integrable_const _).indicator (.of_discrete)).sub (integrable_const _)

private theorem lt_autonomyTime_crash (ha : ∀ n, 0 < a n) (hc : 0 ≤ c) (n : ℕ) :
    {ω | (n : ℕ∞) < autonomyTime (crash a c) ω} = {ω | n ≤ ω} := by
  ext ω
  rw [mem_ofPred_eq, lt_autonomyTime_iff, mem_ofPred_eq]
  refine ⟨fun h => ?_, fun h k hk => by simpa [crash, hk.trans h] using ha k⟩
  by_contra hn
  have := h n le_rfl
  simp only [crash, hn, if_false] at this
  linarith

private theorem real_survive (hp : p ≠ 0) (n : ℕ) :
    (geometricMeasure p).real {ω | n ≤ ω} = (1 - p : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : {ω | n ≤ ω} = {n} ∪ {ω | n + 1 ≤ ω} := by ext; simp; omega
    rw [h, measureReal_union (by simp) .of_discrete, geometricMeasure_real_singleton hp] at ih
    rw [pow_succ]; linarith

/-- The average loss in step `n` over the runs that are still going. -/
private theorem crash_drift (hp : p ≠ 0) (ha : ∀ n, 0 < a n) (hc : 0 ≤ c) (n : ℕ) :
    ∫ ω in {ω | (n : ℕ∞) < autonomyTime (crash a c) ω},
        (crash a c n ω - crash a c (n + 1) ω) ∂(geometricMeasure p)
      = (a n + c - (a (n + 1) + c) * (1 - p)) *
        (geometricMeasure p).real {ω | (n : ℕ∞) < autonomyTime (crash a c) ω} := by
  have hk : ∀ k, n ≤ k → {ω | n ≤ ω} ∩ {ω | k ≤ ω} = {ω : ℕ | k ≤ ω} := fun k hk => by
    ext ω; simpa using fun h => hk.trans h
  have hint : ∀ k, n ≤ k → ∫ ω in {ω | n ≤ ω}, crash a c k ω ∂(geometricMeasure p)
      = (a k + c) * (1 - p) ^ k - c * (1 - p) ^ n := fun k hnk => by
    simp only [crash_eq]
    rw [integral_sub ((integrable_const (a k + c)).indicator .of_discrete) (integrable_const c),
      setIntegral_indicator .of_discrete, hk k hnk]
    simp only [setIntegral_const, smul_eq_mul, real_survive hp]
    ring
  rw [lt_autonomyTime_crash ha hc, integral_sub (integrable_crash n).integrableOn
    (integrable_crash (n + 1)).integrableOn, hint n le_rfl, hint (n + 1) n.le_succ,
    real_survive hp, pow_succ]
  ring

/-- The expected time to a failure that has probability `p` in every step is `1 / p`. -/
public theorem lintegral_crash (hp : p ≠ 0) (ha : ∀ n, 0 < a n) (hc : 0 ≤ c) :
    ∫⁻ ω, (autonomyTime (crash a c) ω : ℝ≥0∞) ∂(geometricMeasure p) = ENNReal.ofReal (1 / p) := by
  have h0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 fun h => hp (Subtype.ext h.symm)
  have h1 : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.2.2
  have hs := hasSum_geometric_of_lt_one h1 (by linarith : 1 - (p : ℝ) < 1)
  rw [lintegral_autonomyTime fun n => .of_discrete]
  simp only [lt_autonomyTime_crash ha hc]
  rw [tsum_congr fun n => (ofReal_measureReal (μ := geometricMeasure p) (s := {ω | n ≤ ω})).symm]
  simp only [real_survive hp]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg h1 n) hs.summable, hs.tsum_eq]
  simp

private theorem crash_const (hp : p ≠ 0) {b : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (n : ℕ) :
    ∫ ω in {ω | (n : ℕ∞) < autonomyTime (crash (fun _ => b) c) ω},
        (crash (fun _ => b) c n ω - crash (fun _ => b) c (n + 1) ω) ∂(geometricMeasure p)
      = (p * (b + c)) *
        (geometricMeasure p).real {ω | (n : ℕ∞) < autonomyTime (crash (fun _ => b) c) ω} := by
  rw [crash_drift hp (fun _ => hb) hc]; ring

/-- A constant buffer `b` with overshoot `c`: the average loss is `p * (b + c)`, and the upper bound
`(b + c) / (p * (b + c))` is the exact expected time. -/
public theorem crash_upper (hp : p ≠ 0) {b : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    ∫⁻ ω, (autonomyTime (crash (fun _ => b) c) ω : ℝ≥0∞) ∂(geometricMeasure p)
        ≤ ENNReal.ofReal ((b + c) / (p * (b + c))) ∧
      ∫⁻ ω, (autonomyTime (crash (fun _ => b) c) ω : ℝ≥0∞) ∂(geometricMeasure p)
        = ENNReal.ofReal ((b + c) / (p * (b + c))) := by
  have h0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 fun h => hp (Subtype.ext h.symm)
  constructor
  · have h := lintegral_autonomyTime_le (μ := geometricMeasure p) (X := crash (fun _ => b) c)
      (δ := p * (b + c)) (c := c) (fun n => .of_discrete) integrable_crash (by positivity)
      (fun n => (crash_const hp hb hc n).ge) (.of_forall fun ω n _ => by
        unfold crash; split_ifs <;> linarith)
    simpa [crash] using h
  · rw [lintegral_crash hp (fun _ => hb) hc]
    congr 1
    have : b + c ≠ 0 := by positivity
    field_simp

/-- With no overshoot the lower bound `b / (p * b)` is the exact expected time. -/
public theorem crash_lower (hp : p ≠ 0) {b : ℝ} (hb : 0 < b) :
    ENNReal.ofReal (b / (p * b))
        ≤ ∫⁻ ω, (autonomyTime (crash (fun _ => b) 0) ω : ℝ≥0∞) ∂(geometricMeasure p) ∧
      ENNReal.ofReal (b / (p * b))
        = ∫⁻ ω, (autonomyTime (crash (fun _ => b) 0) ω : ℝ≥0∞) ∂(geometricMeasure p) := by
  have h0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 fun h => hp (Subtype.ext h.symm)
  have hd := crash_const hp hb (le_refl (0 : ℝ))
  simp only [add_zero] at hd
  constructor
  · have h := integral_div_le_lintegral_autonomyTime (μ := geometricMeasure p)
      (X := crash (fun _ => b) 0) (δ := p * b) (c := p * b) (fun n => .of_discrete)
      integrable_crash (by positivity) (fun n => (hd n).le) (fun n => ?_)
    · simpa [crash] using h
    · refine (le_of_eq ?_).trans (hd n).le
      rw [lt_autonomyTime_crash (fun _ => hb) le_rfl]
      refine setIntegral_congr_fun .of_discrete fun ω (hω : n ≤ ω) => abs_of_nonneg ?_
      simp only [crash, hω, if_true]
      split_ifs <;> simp [hb.le]
  · rw [lintegral_crash hp (fun _ => hb) le_rfl]
    congr 1
    field_simp

/-- With no overshoot the bound on an early end is attained at the first step: the run ends by then
with probability `p`. The expected time `1 / p` does not show this risk. -/
public theorem crash_early (hp : p ≠ 0) {b : ℝ} (hb : 0 < b) :
    (∀ n : ℕ, b * (geometricMeasure p).real {ω | autonomyTime (crash (fun _ => b) 0) ω ≤ n}
      ≤ p * b * n) ∧
    b * (geometricMeasure p).real {ω | autonomyTime (crash (fun _ => b) 0) ω ≤ (1 : ℕ)}
      = p * b * (1 : ℕ) := by
  have hd := crash_const hp hb (le_refl (0 : ℝ))
  simp only [add_zero] at hd
  constructor
  · exact measureReal_autonomyTime_le (fun n => .of_discrete) integrable_crash
      (mul_nonneg p.2.1 hb.le) (.of_forall fun ω => by simp [crash]) (fun n => (hd n).le)
      (.of_forall fun ω n _ => by unfold crash; split_ifs <;> linarith)
  · have h : {ω | autonomyTime (crash (fun _ => b) 0) ω ≤ (1 : ℕ)} = {ω | 1 ≤ ω}ᶜ := by
      rw [← lt_autonomyTime_crash (a := fun _ => b) (fun _ => hb) le_rfl 1]
      ext ω; simp
    rw [h, probReal_compl_eq_one_sub .of_discrete, real_survive hp]
    push_cast; ring

/-! ### A jackpot for the survivors -/

/-- The buffer of a run that survives grows like `2 ^ n`. -/
@[expose] public def jackpot (δ : ℝ) (n : ℕ) : ℝ := 2 * δ + (2 - 2 * δ) * 2 ^ n

/-- Half the runs fail in every step, and the survivors' buffer is `jackpot δ n`. The average loss is
`δ` in every step and the initial buffer is `2`, but the expected time is `2`, less than `2 / δ`. -/
public theorem jackpot_lt {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (∀ n : ℕ, ∫ ω in {ω | (n : ℕ∞) < autonomyTime (crash (jackpot δ) 0) ω},
        (crash (jackpot δ) 0 n ω - crash (jackpot δ) 0 (n + 1) ω) ∂(geometricMeasure half)
      = δ * (geometricMeasure half).real {ω | (n : ℕ∞) < autonomyTime (crash (jackpot δ) 0) ω}) ∧
    ∫⁻ ω, (autonomyTime (crash (jackpot δ) 0) ω : ℝ≥0∞) ∂(geometricMeasure half)
      < ENNReal.ofReal ((∫ ω, crash (jackpot δ) 0 0 ω ∂(geometricMeasure half)) / δ) := by
  intro half
  have hp : half ≠ 0 := fun h => by simpa [half] using congrArg Subtype.val h
  have ha : ∀ n, 0 < jackpot δ n := fun n => by
    have : 0 < 2 - 2 * δ := by linarith
    unfold jackpot; positivity
  refine ⟨fun n => ?_, ?_⟩
  · rw [crash_drift hp ha le_rfl]
    congr 1
    simp only [jackpot, half, pow_succ]; ring
  · rw [lintegral_crash hp ha le_rfl]
    have : ∫ ω, crash (jackpot δ) 0 0 ω ∂(geometricMeasure half) = 2 := by
      simp [crash, jackpot]
    rw [this]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    rw [lt_div_iff₀ h0]
    norm_num [half]
    linarith

/-! ### Two starting buffers -/

/-- A buffer of `3` or `1`, known from the start, that loses `1` in every step. -/
@[expose] public def twoStarts (n : ℕ) (ω : Bool) : ℝ := (if ω then 3 else 1) - n

/-- Over the runs that start with buffer `3`, which have probability `1 / 2`, the expected time is
`3`: the bounds for the event `{true}` meet. -/
public theorem twoStarts_time :
    ∫⁻ ω in {true}, (autonomyTime twoStarts ω : ℝ≥0∞) ∂(uniformOn (univ : Set Bool))
      = ENNReal.ofReal (3 / 2) := by
  have hprob : IsProbabilityMeasure (uniformOn (univ : Set Bool)) :=
    isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    ⟨fun _ => inferInstance, fun _ _ _ => le_rfl, fun _ => le_rfl⟩
  have hint : ∀ f : Bool → ℝ, Integrable f (uniformOn (univ : Set Bool)) := fun f => .of_finite
  have hce : ∀ (f : Bool → ℝ) n, (uniformOn (univ : Set Bool))[f | ℱ n] = f := fun f n =>
    condExp_of_stronglyMeasurable (ℱ.le n) (measurable_of_finite f).stronglyMeasurable (hint f)
  have hstep : ∀ n ω, twoStarts n ω - twoStarts (n + 1) ω = 1 := fun n ω => by
    simp only [twoStarts]; push_cast; ring
  have hhalf : (uniformOn (univ : Set Bool)).real {true} = 1 / 2 := by
    rw [measureReal_def, uniformOn_univ]; simp
  have hstart : ∫ ω in {true}, twoStarts 0 ω ∂(uniformOn (univ : Set Bool)) = 3 / 2 := by
    rw [integral_singleton, hhalf]; norm_num [twoStarts]
  refine le_antisymm ?_ ?_
  · have h := setLIntegral_autonomyTime_le (μ := uniformOn (univ : Set Bool)) (ℱ := ℱ)
      (X := twoStarts) (δ := 1) (c := 0) (fun n => measurable_of_finite _) (fun n => hint _)
      one_pos (fun n => .of_forall fun ω _ => by rw [hce]; exact (hstep n ω).ge)
      (.of_forall fun ω n hn => ?_) (A := {true}) (measurableSet_singleton _)
    · rwa [hstart, zero_mul, add_zero, div_one] at h
    · cases n with
      | zero => cases ω <;> norm_num [twoStarts]
      | succ n =>
        have hpos := lt_autonomyTime_iff.1 (lt_of_lt_of_le
          (by exact_mod_cast n.lt_succ_self : (n : ℕ∞) < (n + 1 : ℕ)) hn) n le_rfl
        cases ω
        · simp only [twoStarts, Bool.false_eq_true, if_false] at hpos ⊢
          have : (n : ℝ) + 1 ≤ 1 := by exact_mod_cast (by exact_mod_cast sub_pos.1 hpos : n < 1)
          push_cast; linarith
        · simp only [twoStarts, if_true] at hpos ⊢
          have : (n : ℝ) + 1 ≤ 3 := by exact_mod_cast (by exact_mod_cast sub_pos.1 hpos : n < 3)
          push_cast; linarith
  · have h := setIntegral_div_le_setLIntegral_autonomyTime (μ := uniformOn (univ : Set Bool))
      (ℱ := ℱ) (X := twoStarts) (δ := 1) (c := 1) (fun n => measurable_of_finite _)
      (fun n => hint _) one_pos (fun n => .of_forall fun ω _ => by rw [hce]; exact (hstep n ω).le)
      (fun n => .of_forall fun ω _ => by rw [hce, hstep]; simp) (A := {true})
      (measurableSet_singleton _)
    rwa [hstart, div_one] at h

/-! ### Losses of zero or one -/

/-- In every step the buffer loses `1` with probability `1 / 2`. -/
@[expose] public noncomputable def coin : Measure (ℕ → Bool) :=
  infinitePi fun _ => uniformOn (univ : Set Bool)

/-- The expected time is between `2 * b` and `2 * (b + 1)`. -/
public theorem coin_time (b : ℝ) :
    ENNReal.ofReal (b / (1 / 2))
        ≤ ∫⁻ ω, (autonomyTime (drain b fun n (ω : ℕ → Bool) => if ω n then 1 else 0) ω : ℝ≥0∞)
          ∂coin ∧
      ∫⁻ ω, (autonomyTime (drain b fun n (ω : ℕ → Bool) => if ω n then 1 else 0) ω : ℝ≥0∞) ∂coin
        ≤ ENNReal.ofReal ((b + 1) / (1 / 2)) := by
  have hprob : IsProbabilityMeasure (uniformOn (univ : Set Bool)) :=
    isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have : IsProbabilityMeasure coin := by unfold coin; infer_instance
  let f : Bool → ℝ := fun x => if x then 1 else 0
  have hf : Measurable f := measurable_of_finite f
  have hm : ∀ n, Measurable fun ω : ℕ → Bool => f (ω n) := fun n => hf.comp (measurable_pi_apply n)
  have hp := measurePreserving_eval_infinitePi fun _ : ℕ => uniformOn (univ : Set Bool)
  have hi : ∀ n, Integrable (fun ω : ℕ → Bool => f (ω n)) coin := fun n =>
    (hp n).integrable_comp_of_integrable (g := f) .of_finite
  have hind : iIndepFun (fun n (ω : ℕ → Bool) => f (ω n)) coin :=
    iIndepFun_infinitePi (X := fun _ => f) fun _ => hf
  have hmean : ∀ n, ∫ ω, f (ω n) ∂coin = 1 / 2 := fun n => by
    have := integral_map (μ := coin) (hp n).measurable.aemeasurable (f := f)
      hf.aestronglyMeasurable
    rw [coin, (hp n).map_eq, integral_fintype .of_finite] at this
    refine this.symm.trans ?_
    simp only [measureReal_def, uniformOn_univ, Fintype.sum_bool, f]
    simp
  have habs : ∀ n (ω : ℕ → Bool), |f (ω n)| = f (ω n) := fun n ω => by
    by_cases h : ω n <;> simp [f, h]
  constructor
  · exact div_le_lintegral_autonomyTime_drain (c := 1 / 2) hm hi hind (by norm_num)
      (fun n => (hmean n).le) fun n => by simp only [habs]; exact (hmean n).le
  · exact lintegral_autonomyTime_drain_le hm hi hind (by norm_num)
      (fun n => (hmean n).ge) (.of_forall fun ω n => by by_cases h : ω n <;> simp [f, h])

end AISafetyAtlas.Examples.Control.AutonomyTime

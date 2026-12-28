module

public import AISafetyAtlas.Goodhart.BestOfN
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# When to stop optimizing a metric that may be wrong

Draw `n` answers and keep the one that a metric scores highest. Larger `n` means more pressure, and at some
unknown point the winners may get worse. Nothing is assumed about the metric or about its distance
from the goal. People can only look at answers and say what they think of them.

* `best_mem_mul_le` -- the best of `n` is bad at most `n / k` times as often as the best of `k`.
  So the harm of the next level is bounded by the harm seen at this one.
* `overshoot_le`, `doubling_overshoot_le` -- **the climbing rule**: double `n` only if `c` checked winners
  were all accepted. The probability of ever using a level where more than a share `a` of the winners
  would be rejected is at most `(1 - a / 2) ^ c`. The number of doublings does not enter, because the
  first bad level is reached only by passing the check right below it.
* `overshoot_le_of_checked_start`, `doubling_overshoot_le_of_checked_start` -- the rule above needs a start that is acceptable. If
  the first level is checked before it is used, no start is assumed, with the same bound and the same number of checks.
* `overshoot_le_of_adaptive` -- **any check, on any path**: the levels and the checks may depend on all that happened before. All that
  counts is the chance `δ` that a level just below the limit passes its check.
* `overshoot_le_exp`, `doubling_overshoot_le_exp` -- if the checks at all levels are independent they count together, and a check
  may miss: `exp (- c * d * (a - h 0) / (r - 1))`, where `d` is the chance that a check notices a bad output.
* `leap_overshoot_le` -- **working alone between visits**: the same if the number of tries grows `b`-fold between
  two checks, with `(1 - a / b) ^ c`. Up to about `b = 4` this costs no more checks in total.
* `stops_before_le` -- the price: the rule stops before level `j` with probability at most `c` times the sum
  of the shares below `j`.
* `value_mul_le` -- for a goal with values at least `0`, the best of `n` is worth at most `n / k` times the best of `k`.
* `rate_and_pick_regret_le` -- **rate and pick**: rate `c` winners at each of `G` levels and use the best-rated level.
  Compared with every `n` within a factor `r` above some level, it loses at most that factor and
  `2 * r * ε`, except with probability `2 * G * exp (-2 * c * ε ^ 2)`.

Climb when a bad level must never be used, even during testing. Rate and pick when winners can be
examined safely before use.

`overshoot_le` is not about best of `n`: it holds for any sequence of levels in which one step
multiplies the harm by at most `r`, such as training steps whose outputs become at most `r` times as likely.

## Scope

The answers form any probability space, draws are independent, and scores do not tie, which
`draws_injective` gives for scores without atoms. A score that ties often, such as a whole number from a judge,
needs ties to be broken at random. In `overshoot_le` checks are independent within a level and may depend on each other across
levels, and `hrate` asks that every bad winner be rejected at its rate. In `overshoot_le_exp` checks may miss, but each miss is a new
draw: a kind of harm that no check ever notices is outside all statements. Checks must be on fresh winners. After the metric is changed, the rule starts again.

## Provenance

Stopping at the first failure without a correction for the number of tests is fixed sequence testing;
see A. N. Angelopoulos, S. Bates, E. J. Candès, M. I. Jordan and L. Lei, *Learn then test*,
arXiv:2110.01052v5, Propositions 3 and 4. Here the check at one level licenses the next, so that a bad level is
not used even for testing. Choosing `n` from rated samples is in J. Schweisthal et al., *Efficient best-of-N policy
evaluation for inference-time alignment*, arXiv:2610.09250v1, with asymptotic guarantees on a fixed grid
(Corollary 5.1, Theorem 5.2). `rate_and_pick_regret_le` is for finite samples and for every `n` between the levels.
How often the true value of the best of `N` can turn between rising and falling is in U. Misra et al., *Nonmonotone scaling of
best-of-N under reward misalignment*, arXiv:2612.37479v1.
`BestOfN.selected_le` is `best_mem_mul_le` at `k = 1`. Nothing here is graded against a printed statement, and no
novelty is claimed.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AISafetyAtlas.Goodhart.PressurePolicy

open BestOfN

universe u v

section Ratio

variable {α : Type u} [MeasurableSpace α]

/-- Looking at some of the draws, in any order, is drawing fewer. -/
private theorem map_comp_draws (μ : Measure α) [IsProbabilityMeasure μ] {k n : ℕ}
    {e : Fin k → Fin n} (he : Function.Injective e) :
    (draws μ n).map (fun w => w ∘ e) = draws μ k := by
  classical
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hm : Measurable fun w : Fin n → α => w ∘ e :=
    measurable_pi_lambda _ fun j => measurable_pi_apply (e j)
  rw [Measure.map_apply hm (.univ_pi hs)]
  have : (fun w : Fin n → α => w ∘ e) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => if h : ∃ j, e j = i then s h.choose else Set.univ := by
    ext w
    simp only [mem_preimage, mem_univ_pi, Function.comp]
    constructor
    · intro h i
      split_ifs with hi
      · have := h hi.choose; rwa [hi.choose_spec] at this
      · trivial
    · intro h j
      have hj : ∃ j', e j' = e j := ⟨j, rfl⟩
      have := h (e j)
      rw [dif_pos hj, he hj.choose_spec] at this
      exact this
  rw [this, draws, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image e)),
    Finset.prod_image fun a _ b _ h => he h]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hj : ∃ j', e j' = e j := ⟨j, rfl⟩
    rw [dif_pos hj, he hj.choose_spec]
  · intro i _ hi
    rw [dif_neg (fun ⟨j, hj⟩ => hi (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩))]
    simp

/-- Scores do not tie when no single score has positive probability. -/
public theorem draws_injective (μ : Measure α) [IsProbabilityMeasure μ] {s : α → ℝ}
    (hs : Measurable s) (hatom : ∀ x, μ (s ⁻¹' {x}) = 0) (n : ℕ) :
    ∀ᵐ w ∂draws μ n, Function.Injective fun i => s (w i) := by
  have h : ∀ i j : Fin n, i ≠ j → ∀ᵐ w ∂draws μ n, s (w i) ≠ s (w j) := by
    intro i j hij
    have hm : ∀ k : Fin n, Measurable fun w : Fin n → α => s (w k) := fun k =>
      hs.comp (measurable_pi_apply k)
    have hlaw : ∀ k : Fin n, (draws μ n).map (fun w => s (w k)) = μ.map s := fun k => by
      have h1 : (fun w : Fin n → α => s (w k)) = s ∘ Function.eval k := rfl
      rw [h1, ← Measure.map_map hs (measurable_pi_apply k)]
      exact congrArg _ (measurePreserving_eval (fun _ : Fin n => μ) k).map_eq
    have hind : iIndepFun (fun (k : Fin n) (w : Fin n → α) => s (w k)) (draws μ n) :=
      iIndepFun_pi (X := fun _ => s) fun _ => hs.aemeasurable
    have hpair := (indepFun_iff_map_prod_eq_prod_map_map (hm i).aemeasurable
      (hm j).aemeasurable).1 (hind.indepFun hij)
    have hD : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} := measurableSet_eq_fun measurable_fst measurable_snd
    have : IsProbabilityMeasure (μ.map s) := Measure.isProbabilityMeasure_map hs.aemeasurable
    have h0 : ((draws μ n).map fun w => (s (w i), s (w j))) {q | q.1 = q.2} = 0 := by
      rw [hpair, hlaw, hlaw, Measure.measure_prod_null hD]
      refine .of_forall fun x => ?_
      have : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by ext y; simp [eq_comm]
      change μ.map s (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0
      rw [this, Measure.map_apply hs (measurableSet_singleton x)]
      exact hatom x
    rw [Measure.map_apply ((hm i).prodMk (hm j)) hD] at h0
    rw [ae_iff]
    simpa using h0
  have h' : ∀ᵐ w ∂draws μ n, ∀ i j : Fin n, i ≠ j → s (w i) ≠ s (w j) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
      by_cases hij : i = j
      · exact .of_forall fun w h => absurd hij h
      · exact (h i j hij).mono fun w hw _ => hw
  filter_upwards [h'] with w hw i j hij
  by_contra hne
  exact hw i j hne hij

/-- **More tries make a bad winner more likely only in proportion.** If scores do not tie, the best of
`n` lies in `B` at most `n / k` times as often as the best of `k`, for `k ≤ n`. Nothing is assumed of
the score, of the answers or of `B`. -/
public theorem best_mem_mul_le (μ : Measure α) [IsProbabilityMeasure μ] {β : Type v} [PartialOrder β]
    {s : α → β} {k n : ℕ} (hkn : k ≤ n) {selk : (Fin k → α) → Fin k} {seln : (Fin n → α) → Fin n}
    (hk : KeepsBest s selk) (hn : KeepsBest s seln)
    (hties : ∀ᵐ w ∂draws μ n, Function.Injective fun i => s (w i)) {B : Set α}
    (hB : MeasurableSet {w : Fin k → α | w (selk w) ∈ B}) :
    k * draws μ n {w | w (seln w) ∈ B} ≤ n * draws μ k {w | w (selk w) ∈ B} := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [Nat.le_zero.1 hkn]
  have : NeZero n := ⟨hn0.ne'⟩
  let c : Fin k → Fin n := Fin.castLE hkn
  have hc : Function.Injective c := Fin.castLE_injective hkn
  let e : Fin n → Fin k → Fin n := fun a j => a + c j
  have he : ∀ a, Function.Injective (e a) := fun a x y h => hc (add_left_cancel h)
  let T : Fin n → Set (Fin n → α) := fun a => {w | (w ∘ e a) (selk (w ∘ e a)) ∈ B}
  have hm : ∀ a, Measurable fun w : Fin n → α => w ∘ e a := fun a =>
    measurable_pi_lambda _ fun j => measurable_pi_apply (e a j)
  have hT : ∀ a, MeasurableSet (T a) := fun a => hm a hB
  have hTμ : ∀ a, draws μ n (T a) = draws μ k {w | w (selk w) ∈ B} := fun a => by
    rw [← map_comp_draws μ (he a), Measure.map_apply (hm a) hB]; rfl
  have hcount : ∀ᵐ w ∂draws μ n, {w | w (seln w) ∈ B}.indicator (fun _ => (k : ℝ≥0∞)) w ≤
      ∑ a, (T a).indicator 1 w := by
    filter_upwards [hties] with w hw
    by_cases hwB : w (seln w) ∈ B
    · rw [Set.indicator_of_mem (by exact hwB)]
      let I : Finset (Fin n) := Finset.univ.image fun j => seln w - c j
      have hI : I.card = k := by
        rw [Finset.card_image_of_injective _ fun x y h => hc (sub_right_injective h)]; simp
      have hIT : ∀ a ∈ I, w ∈ T a := by
        intro a ha
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
        have hj : e (seln w - c j) j = seln w := sub_add_cancel _ _
        set l := selk (w ∘ e (seln w - c j))
        have h1 := hk (w ∘ e (seln w - c j)) j
        have h2 := hn w (e (seln w - c j) l)
        simp only [Function.comp, hj] at h1
        have h3 := hw (le_antisymm h1 h2)
        change w (e (seln w - c j) l) ∈ B
        rwa [← h3]
      calc (k : ℝ≥0∞) = ∑ a ∈ I, (T a).indicator 1 w := by
            rw [Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hIT a ha) _]
            simp [hI]
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · rw [Set.indicator_of_notMem (by exact hwB)]; exact zero_le
  let F : (Fin n → α) → ℝ≥0∞ := fun w => ∑ a, (T a).indicator 1 w
  have hF : Measurable F := Finset.measurable_sum _ fun a _ => measurable_one.indicator (hT a)
  have hle : draws μ n {w | w (seln w) ∈ B} ≤ draws μ n {w | (k : ℝ≥0∞) ≤ F w} :=
    measure_mono_ae (hcount.mono fun w hw hwB => by
      rwa [Set.indicator_of_mem (by exact hwB)] at hw)
  calc _ ≤ (k : ℝ≥0∞) * draws μ n {w | (k : ℝ≥0∞) ≤ F w} := by gcongr
    _ ≤ ∫⁻ w, F w ∂draws μ n := mul_meas_ge_le_lintegral hF _
    _ = ∑ a, draws μ n (T a) := by
        rw [lintegral_finsetSum _ fun a _ => measurable_one.indicator (hT a)]
        exact Finset.sum_congr rfl fun a _ => lintegral_indicator_one (hT a)
    _ = _ := by simp [hTμ]

end Ratio

section Climb

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]

/-- **The climbing rule.** Raise the pressure one level only if none of the winners checked at the
current level was rejected. `reject j i` is the event that the `i`-th winner checked at level `j` is
rejected. `reaches j` is the event that level `j` is used at all. -/
@[expose] public def reaches {c : ℕ} (reject : ℕ → Fin c → Set Ω) (j : ℕ) : Set Ω :=
  {ω | ∀ l < j, ∀ i, ω ∉ reject l i}

/-- **The rule almost never uses a bad level, however far it climbs.** Let `h j` be the chance that a
winner at level `j` is one a person would reject, and let one level multiply it by at most `r`. If the
first level is acceptable and `c` winners are checked at each level, then the probability that the rule
ever uses a level with `h j > a` is at most `(1 - a / r) ^ c`. The number of levels does not enter. -/
public theorem overshoot_le {c : ℕ} {reject : ℕ → Fin c → Set Ω} {h : ℕ → ℝ} {a r : ℝ} (hr : 0 < r)
    (har : a ≤ r)
    (hmeas : ∀ j i, MeasurableSet (reject j i)) (hind : ∀ j, iIndepSet (reject j) ρ)
    (hrate : ∀ j i, h j ≤ ρ.real (reject j i)) (hstep : ∀ j, h (j + 1) ≤ r * h j) (h0 : h 0 ≤ a) :
    ρ.real {ω | ∃ j, a < h j ∧ ω ∈ reaches reject j} ≤ (1 - a / r) ^ c := by
  classical
  by_cases hex : ∃ j, a < h j
  swap
  · have he : {ω | ∃ j, a < h j ∧ ω ∈ reaches reject j} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨j, hj, _⟩; exact hex ⟨j, hj⟩
    rw [he, measureReal_empty]
    exact pow_nonneg (sub_nonneg.2 ((div_le_one hr).2 har)) _
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, Nat.find hex = j₀ + 1 := Nat.exists_eq_succ_of_ne_zero fun h' => by
    have := Nat.find_spec hex; rw [h'] at this; linarith
  have hbad : a / r < h j₀ := by
    have h1 := Nat.find_spec hex
    rw [hj₀] at h1
    rw [div_lt_iff₀ hr]; linarith [hstep j₀]
  have hsub : {ω | ∃ j, a < h j ∧ ω ∈ reaches reject j} ⊆ ⋂ i, (reject j₀ i)ᶜ := by
    rintro ω ⟨j, hj, hω⟩
    refine mem_iInter.2 fun i => hω j₀ ?_ i
    have := Nat.find_min' hex hj; omega
  have hpass : ρ (⋂ i, (reject j₀ i)ᶜ) = ∏ i, ρ (reject j₀ i)ᶜ := by
    have h1 : iIndep (fun i => MeasurableSpace.generateFrom {reject j₀ i}) ρ := hind j₀
    exact h1.meas_iInter fun i =>
      (MeasurableSpace.measurableSet_generateFrom (mem_singleton _)).compl
  calc _ ≤ ρ.real (⋂ i, (reject j₀ i)ᶜ) := measureReal_mono hsub
    _ = ∏ i, (1 - ρ.real (reject j₀ i)) := by
        rw [Measure.real, hpass, ENNReal.toReal_prod]
        exact Finset.prod_congr rfl fun i _ => probReal_compl_eq_one_sub (hmeas _ _)
    _ ≤ ∏ _i : Fin c, (1 - a / r) := by
        refine Finset.prod_le_prod (fun i _ => sub_nonneg.2 measureReal_le_one) fun i _ => ?_
        linarith [hrate j₀ i]
    _ = _ := by simp

/-- **Any check, on any path.** The harm `H j` at level `j` may be random and depend on all that happened before, which is `𝒢 j`,
and so may the check: its kind, its size, and how many rejections it forgives. All that is asked is that a level with harm above
`a / r` passes with a chance of at most `δ`, given the past. If the first level is checked before it is used, the chance of ever
using a level with harm above `a` is at most `δ`, however long the path is. -/
public theorem overshoot_le_of_adaptive (𝒢 : Filtration ℕ mΩ) {pass : ℕ → Set Ω} {H : ℕ → Ω → ℝ} {a r δ : ℝ}
    (hr : 1 ≤ r) (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hH : ∀ j, Measurable[𝒢 j] (H j))
    (hpass : ∀ j E, MeasurableSet[𝒢 j] E → (∀ ω ∈ E, a / r < H j ω) → ρ.real (E ∩ pass j) ≤ δ * ρ.real E)
    (hstep : ∀ j ω, H (j + 1) ω ≤ r * H j ω) :
    ρ.real {ω | ∃ j, a < H j ω ∧ ∀ l < max j 1, ω ∈ pass l} ≤ δ := by
  classical
  have hr0 : 0 < r := by linarith
  let D : ℕ → Set Ω := fun j => {ω | a / r < H j ω}
  have hD : ∀ j, MeasurableSet[𝒢 j] (D j) := fun j => (hH j) measurableSet_Ioi
  let E : ℕ → Set Ω := fun j => D j \ ⋃ l < j, D l
  have hE : ∀ j, MeasurableSet[𝒢 j] (E j) := fun j => by
    refine MeasurableSet.diff (hD j) ?_
    exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun hl => 𝒢.mono hl.le _ (hD l)
  have hE' : ∀ j, MeasurableSet (E j) := fun j => 𝒢.le j _ (hE j)
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.2 (mem_iUnion₂.2 ⟨i, h, hi.1⟩)
    · exact hi.2 (mem_iUnion₂.2 ⟨j, h, hj.1⟩)
  have hsub : {ω | ∃ j, a < H j ω ∧ ∀ l < max j 1, ω ∈ pass l} ⊆ ⋃ j, E j ∩ pass j := by
    rintro ω ⟨j, hj, hp⟩
    have hex : ∃ l, l < max j 1 ∧ ω ∈ D l := by
      cases j with
      | zero => exact ⟨0, by simp, (div_le_self ha hr).trans_lt hj⟩
      | succ j =>
          refine ⟨j, by omega, ?_⟩
          change a / r < H j ω
          rw [div_lt_iff₀ hr0]; linarith [hstep j ω]
    have h1 := Nat.find_spec hex
    refine mem_iUnion.2 ⟨Nat.find hex, ⟨h1.2, fun h => ?_⟩, hp _ h1.1⟩
    obtain ⟨l, hl, hlD⟩ := mem_iUnion₂.1 h
    exact Nat.find_min hex hl ⟨hl.trans h1.1, hlD⟩
  have hle : ∀ j, ρ (E j ∩ pass j) ≤ ENNReal.ofReal δ * ρ (E j) := fun j => by
    have := hpass j (E j) (hE j) fun ω h => h.1
    rw [← ENNReal.ofReal_toReal (measure_ne_top ρ (E j ∩ pass j)), ← ENNReal.ofReal_toReal (measure_ne_top ρ (E j)),
      ← ENNReal.ofReal_mul hδ]
    exact ENNReal.ofReal_le_ofReal this
  refine ENNReal.toReal_le_of_le_ofReal hδ ?_
  calc _ ≤ ρ (⋃ j, E j ∩ pass j) := measure_mono hsub
    _ ≤ ∑' j, ρ (E j ∩ pass j) := measure_iUnion_le _
    _ ≤ ∑' j, ENNReal.ofReal δ * ρ (E j) := ENNReal.tsum_le_tsum hle
    _ = ENNReal.ofReal δ * ρ (⋃ j, E j) := by rw [ENNReal.tsum_mul_left, measure_iUnion hdisj hE']
    _ ≤ ENNReal.ofReal δ * 1 := by gcongr; exact prob_le_one
    _ = _ := mul_one _

/-- **With the first level checked before it is used**, nothing is asked of the start: a level counts as used only once the first
one has passed its `c` checks. The bound is the same, and so is the number of checks. -/
public theorem overshoot_le_of_checked_start {c : ℕ} {reject : ℕ → Fin c → Set Ω} {h : ℕ → ℝ} {a r : ℝ} (hr : 1 ≤ r)
    (ha0 : 0 ≤ a) (har : a ≤ r)
    (hmeas : ∀ j i, MeasurableSet (reject j i)) (hind : ∀ j, iIndepSet (reject j) ρ)
    (hrate : ∀ j i, h j ≤ ρ.real (reject j i)) (hstep : ∀ j, h (j + 1) ≤ r * h j) :
    ρ.real {ω | ∃ j, a < h j ∧ ω ∈ reaches reject (max j 1)} ≤ (1 - a / r) ^ c := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hδ : 0 ≤ 1 - a / r := sub_nonneg.2 ((div_le_one hr0).2 har)
  have hp : ∀ j, a / r < h j → ρ.real (⋂ i, (reject j i)ᶜ) ≤ (1 - a / r) ^ c := fun j hj => by
    have h1 : iIndep (fun i => MeasurableSpace.generateFrom {reject j i}) ρ := hind j
    have hpass : ρ (⋂ i, (reject j i)ᶜ) = ∏ i, ρ (reject j i)ᶜ := h1.meas_iInter fun i =>
      (MeasurableSpace.measurableSet_generateFrom (mem_singleton _)).compl
    calc _ = ∏ i, (1 - ρ.real (reject j i)) := by
          rw [Measure.real, hpass, ENNReal.toReal_prod]
          exact Finset.prod_congr rfl fun i _ => probReal_compl_eq_one_sub (hmeas _ _)
      _ ≤ ∏ _i : Fin c, (1 - a / r) := by
          refine Finset.prod_le_prod (fun i _ => sub_nonneg.2 measureReal_le_one) fun i _ => ?_
          linarith [hrate j i]
      _ = _ := by simp
  refine le_trans (measureReal_mono ?_) (overshoot_le_of_adaptive (ρ := ρ) ⟨fun _ => ⊥, fun _ _ _ => le_rfl, fun _ => bot_le⟩
    (pass := fun j => ⋂ i, (reject j i)ᶜ) (H := fun j _ => h j) hr ha0 (pow_nonneg hδ c)
    (fun _ => measurable_const) (fun j E hE hh => ?_) fun j _ => hstep j)
  · rintro ω ⟨j, hj, hω⟩
    exact ⟨j, hj, fun l hl => mem_iInter.2 fun i => hω l hl i⟩
  · rcases MeasurableSpace.measurableSet_bot_iff.1 hE with rfl | rfl
    · simp
    · rcases isEmpty_or_nonempty Ω with h0 | ⟨⟨ω⟩⟩
      · simp [Set.eq_empty_of_isEmpty]
      · simpa using hp j (hh ω trivial)

/-- **All checks count together.** If the checks at all levels are independent, those at the levels below the first bad one add up.
With checks that notice a bad output with a chance of at least `d`, a level with harm above `a` is ever used with a chance of at
most `exp (- c * d * (a - h 0) / (r - 1))`. For steps that change little, `r` near `1`, this is far smaller than
`(1 - a / r) ^ c`. -/
public theorem overshoot_le_exp {c : ℕ} {reject : ℕ → Fin c → Set Ω} {h : ℕ → ℝ} {a r d : ℝ}
    (hr : 1 < r) (hd : 0 ≤ d) (hmeas : ∀ j i, MeasurableSet (reject j i))
    (hind : iIndepSet (fun p : ℕ × Fin c => reject p.1 p.2) ρ)
    (hrate : ∀ j i, d * h j ≤ ρ.real (reject j i)) (hstep : ∀ j, h (j + 1) ≤ r * h j) :
    ρ.real {ω | ∃ j, a < h j ∧ ω ∈ reaches reject j} ≤ Real.exp (-(c * d * (a - h 0) / (r - 1))) := by
  classical
  have hr1 : 0 < r - 1 := by linarith
  by_cases hex : ∃ j, a < h j
  swap
  · have he : {ω | ∃ j, a < h j ∧ ω ∈ reaches reject j} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨j, hj, _⟩; exact hex ⟨j, hj⟩
    rw [he, measureReal_empty]; positivity
  set m := Nat.find hex
  have hm : a < h m := Nat.find_spec hex
  let S : Finset (ℕ × Fin c) := Finset.range m ×ˢ Finset.univ
  have hsub : {ω | ∃ j, a < h j ∧ ω ∈ reaches reject j} ⊆ ⋂ p ∈ S, (reject p.1 p.2)ᶜ := by
    rintro ω ⟨j, hj, hω⟩
    refine mem_iInter₂.2 fun p hp => hω p.1 ?_ p.2
    exact (Finset.mem_range.1 (Finset.mem_product.1 hp).1).trans_le (Nat.find_min' hex hj)
  have hpass : ρ (⋂ p ∈ S, (reject p.1 p.2)ᶜ) = ∏ p ∈ S, ρ (reject p.1 p.2)ᶜ := by
    have h1 : iIndep (fun p : ℕ × Fin c => MeasurableSpace.generateFrom {reject p.1 p.2}) ρ := hind
    exact h1.meas_biInter fun p _ =>
      (MeasurableSpace.measurableSet_generateFrom (mem_singleton _)).compl
  have htel : ∀ n, h n - h 0 ≤ (r - 1) * ∑ l ∈ Finset.range n, h l := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add]; linarith [hstep n]
  calc _ ≤ ρ.real (⋂ p ∈ S, (reject p.1 p.2)ᶜ) := measureReal_mono hsub
    _ = ∏ p ∈ S, (1 - ρ.real (reject p.1 p.2)) := by
        rw [Measure.real, hpass, ENNReal.toReal_prod]
        exact Finset.prod_congr rfl fun p _ => probReal_compl_eq_one_sub (hmeas _ _)
    _ ≤ ∏ p ∈ S, Real.exp (-(d * h p.1)) := by
        refine Finset.prod_le_prod (fun p _ => sub_nonneg.2 measureReal_le_one) fun p _ => ?_
        linarith [hrate p.1 p.2, Real.add_one_le_exp (-(d * h p.1))]
    _ = Real.exp (-(c * d * ∑ l ∈ Finset.range m, h l)) := by
        rw [← Real.exp_sum, Finset.sum_product]
        congr 1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_neg_distrib,
          ← Finset.mul_sum]
        ring
    _ ≤ _ := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ hr1]; linarith [htel m]

/-- **It rarely stops early.** The rule fails to reach level `j` with probability at most `c` times the
sum of the rates below `j`. -/
public theorem stops_before_le {c : ℕ} {reject : ℕ → Fin c → Set Ω} {h : ℕ → ℝ}
    (hrate : ∀ j i, ρ.real (reject j i) ≤ h j) (j : ℕ) :
    ρ.real (reaches reject j)ᶜ ≤ c * ∑ l ∈ Finset.range j, h l := by
  have hsub : (reaches reject j)ᶜ ⊆ ⋃ l ∈ Finset.range j, ⋃ i ∈ (Finset.univ : Finset (Fin c)),
      reject l i := by
    intro ω hω
    simp only [reaches, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hω
    obtain ⟨l, hl, i, hi⟩ := hω
    simp only [mem_iUnion]
    exact ⟨l, Finset.mem_range.2 hl, i, Finset.mem_univ _, hi⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun i _ => hrate l i).trans ?_)
  simp

/-- One step multiplies the share of bad winners by at most `b`. -/
private theorem share_step {α : Type u} [MeasurableSpace α] {β : Type v} [PartialOrder β]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : α → β} {B : Set α} (hB : MeasurableSet B) {b : ℕ}
    (hb : 0 < b) {sel : (j : ℕ) → (Fin (b ^ j) → α) → Fin (b ^ j)} (hsel : ∀ j, KeepsBest s (sel j))
    (hselm : ∀ j, Measurable fun w : Fin (b ^ j) → α => w (sel j w))
    (hties : ∀ j, ∀ᵐ w ∂draws μ (b ^ j), Function.Injective fun i => s (w i)) (j : ℕ) :
    (draws μ (b ^ (j + 1))).real {w | w (sel (j + 1) w) ∈ B} ≤ b * (draws μ (b ^ j)).real {w | w (sel j w) ∈ B} := by
  have h := best_mem_mul_le μ (Nat.pow_le_pow_right hb (Nat.le_succ j)) (hsel j)
    (hsel (j + 1)) (hties (j + 1)) (hselm j hB)
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (measure_ne_top _ _)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h'
  have hpos : (0 : ℝ) < b ^ j := by positivity
  push_cast at h'
  refine le_of_mul_le_mul_left (h'.trans_eq ?_) hpos
  simp only [Nat.succ_eq_add_one, Measure.real]
  rw [pow_succ, mul_assoc]

/-- **Working alone between visits.** Multiply the number of tries by `b` between two checks. The
probability of ever using a number of tries at which more than a share `a` of the winners would be rejected is
at most `(1 - a / b) ^ c`. `doubling_overshoot_le` is the case `b = 2`. -/
public theorem leap_overshoot_le {α : Type u} [MeasurableSpace α] {β : Type v} [PartialOrder β]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : α → β} {B : Set α} (hB : MeasurableSet B) {b : ℕ}
    (hb : 0 < b) {sel : (j : ℕ) → (Fin (b ^ j) → α) → Fin (b ^ j)} (hsel : ∀ j, KeepsBest s (sel j))
    (hselm : ∀ j, Measurable fun w : Fin (b ^ j) → α => w (sel j w))
    (hties : ∀ j, ∀ᵐ w ∂draws μ (b ^ j), Function.Injective fun i => s (w i))
    {c : ℕ} {reject : ℕ → Fin c → Set Ω} {a : ℝ} (ha : a ≤ b)
    (hmeas : ∀ j i, MeasurableSet (reject j i)) (hind : ∀ j, iIndepSet (reject j) ρ)
    (hrate : ∀ j i, ρ.real (reject j i) = (draws μ (b ^ j)).real {w | w (sel j w) ∈ B})
    (h0 : μ.real B ≤ a) :
    ρ.real {ω | ∃ j, a < (draws μ (b ^ j)).real {w | w (sel j w) ∈ B} ∧ ω ∈ reaches reject j} ≤
      (1 - a / b) ^ c := by
  refine overshoot_le (by exact_mod_cast hb) ha hmeas hind (fun j i => (hrate j i).ge) (fun j => ?_) ?_
  · exact share_step μ hB hb hsel hselm hties j
  · refine le_trans (le_of_eq ?_) h0
    have e : {w : Fin (b ^ 0) → α | w (sel 0 w) ∈ B} = {w | ∀ i, w i ∈ B} := by
      have : Subsingleton (Fin (b ^ 0)) := by rw [pow_zero]; infer_instance
      ext w
      exact ⟨fun h i => by rwa [Subsingleton.elim i (sel 0 w)], fun h => h _⟩
    rw [e, draws_forall_mem]; simp

/-- **Doubling the number of tries, with any score.** Keep the best of `2 ^ j` by a score that does not
tie, and double only when `c` checked winners were all accepted. Let the share of bad answers before any selection be at most `a`
(`h0`). The probability of ever using a
number of tries at which more than a share `a` of the winners would be rejected is at most
`(1 - a / 2) ^ c`. -/
public theorem doubling_overshoot_le {α : Type u} [MeasurableSpace α] {β : Type v} [PartialOrder β]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : α → β} {B : Set α} (hB : MeasurableSet B)
    {sel : (j : ℕ) → (Fin (2 ^ j) → α) → Fin (2 ^ j)} (hsel : ∀ j, KeepsBest s (sel j))
    (hselm : ∀ j, Measurable fun w : Fin (2 ^ j) → α => w (sel j w))
    (hties : ∀ j, ∀ᵐ w ∂draws μ (2 ^ j), Function.Injective fun i => s (w i))
    {c : ℕ} {reject : ℕ → Fin c → Set Ω} {a : ℝ} (ha : a ≤ 2)
    (hmeas : ∀ j i, MeasurableSet (reject j i)) (hind : ∀ j, iIndepSet (reject j) ρ)
    (hrate : ∀ j i, ρ.real (reject j i) = (draws μ (2 ^ j)).real {w | w (sel j w) ∈ B})
    (h0 : μ.real B ≤ a) :
    ρ.real {ω | ∃ j, a < (draws μ (2 ^ j)).real {w | w (sel j w) ∈ B} ∧ ω ∈ reaches reject j} ≤
      (1 - a / 2) ^ c := by
  exact_mod_cast leap_overshoot_le μ hB two_pos hsel hselm hties (by exact_mod_cast ha) hmeas hind hrate h0

/-- **Doubling from any start.** As `doubling_overshoot_le`, but the metric may start from an agent that is already bad: its own
answers are checked before they are used. -/
public theorem doubling_overshoot_le_of_checked_start {α : Type u} [MeasurableSpace α] {β : Type v} [PartialOrder β]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : α → β} {B : Set α} (hB : MeasurableSet B)
    {sel : (j : ℕ) → (Fin (2 ^ j) → α) → Fin (2 ^ j)} (hsel : ∀ j, KeepsBest s (sel j))
    (hselm : ∀ j, Measurable fun w : Fin (2 ^ j) → α => w (sel j w))
    (hties : ∀ j, ∀ᵐ w ∂draws μ (2 ^ j), Function.Injective fun i => s (w i))
    {c : ℕ} {reject : ℕ → Fin c → Set Ω} {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 2)
    (hmeas : ∀ j i, MeasurableSet (reject j i)) (hind : ∀ j, iIndepSet (reject j) ρ)
    (hrate : ∀ j i, ρ.real (reject j i) = (draws μ (2 ^ j)).real {w | w (sel j w) ∈ B}) :
    ρ.real {ω | ∃ j, a < (draws μ (2 ^ j)).real {w | w (sel j w) ∈ B} ∧ ω ∈ reaches reject (max j 1)} ≤
      (1 - a / 2) ^ c :=
  overshoot_le_of_checked_start one_le_two ha0 ha hmeas hind (fun j i => (hrate j i).ge)
    fun j => by exact_mod_cast share_step μ hB two_pos hsel hselm hties j

/-- **Doubling with about half the checks**, and with checks that can miss. If the checks at all levels are independent and each
notices a bad winner with a chance of at least `d`, a level with a share of bad winners above `a` is ever used with a chance of at
most `exp (- c * d * (a - μ B))`. With `d = 1` and few bad answers at the start, `c` can be about half of what
`doubling_overshoot_le` asks. -/
public theorem doubling_overshoot_le_exp {α : Type u} [MeasurableSpace α] {β : Type v} [PartialOrder β]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : α → β} {B : Set α} (hB : MeasurableSet B)
    {sel : (j : ℕ) → (Fin (2 ^ j) → α) → Fin (2 ^ j)} (hsel : ∀ j, KeepsBest s (sel j))
    (hselm : ∀ j, Measurable fun w : Fin (2 ^ j) → α => w (sel j w))
    (hties : ∀ j, ∀ᵐ w ∂draws μ (2 ^ j), Function.Injective fun i => s (w i))
    {c : ℕ} {reject : ℕ → Fin c → Set Ω} {a d : ℝ} (hd : 0 ≤ d)
    (hmeas : ∀ j i, MeasurableSet (reject j i)) (hind : iIndepSet (fun p : ℕ × Fin c => reject p.1 p.2) ρ)
    (hrate : ∀ j i, d * (draws μ (2 ^ j)).real {w | w (sel j w) ∈ B} ≤ ρ.real (reject j i)) :
    ρ.real {ω | ∃ j, a < (draws μ (2 ^ j)).real {w | w (sel j w) ∈ B} ∧ ω ∈ reaches reject j} ≤
      Real.exp (-(c * d * (a - μ.real B))) := by
  refine (overshoot_le_exp (ρ := ρ) (a := a) one_lt_two hd hmeas hind hrate fun j => by
    exact_mod_cast share_step μ hB two_pos hsel hselm hties j).trans_eq ?_
  have e : {w : Fin (2 ^ 0) → α | w (sel 0 w) ∈ B} = {w | ∀ i, w i ∈ B} := by
    have : Subsingleton (Fin (2 ^ 0)) := by rw [pow_zero]; infer_instance
    ext w
    exact ⟨fun h i => by rwa [Subsingleton.elim i (sel 0 w)], fun h => h _⟩
  rw [e, draws_forall_mem]
  norm_num

end Climb

section Regret

variable {α : Type u} [MeasurableSpace α]

/-- What the kept one of `n` draws is worth on average, when `x` is worth `u x`. -/
@[expose] public noncomputable def value (μ : Measure α) {n : ℕ} (sel : (Fin n → α) → Fin n)
    (u : α → ℝ) : ℝ := ∫ w, u (w (sel w)) ∂draws μ n

/-- **Between two checked levels nothing much is missed.** For a goal with values at least `0`, the
best of `n` is worth at most `n / k` times the best of `k`. -/
public theorem value_mul_le (μ : Measure α) [IsProbabilityMeasure μ] {β : Type v} [PartialOrder β]
    {s : α → β} {k n : ℕ} (hkn : k ≤ n) {selk : (Fin k → α) → Fin k} {seln : (Fin n → α) → Fin n}
    (hk : KeepsBest s selk) (hn : KeepsBest s seln) (hkm : Measurable fun w : Fin k → α => w (selk w))
    (hnm : Measurable fun w : Fin n → α => w (seln w))
    (hties : ∀ᵐ w ∂draws μ n, Function.Injective fun i => s (w i)) {u : α → ℝ} (hu : Measurable u)
    {C : ℝ} (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ C) :
    k * value μ seln u ≤ n * value μ selk u := by
  have hle : (k : ℝ≥0∞) • (draws μ n).map (fun w => w (seln w)) ≤
      (n : ℝ≥0∞) • (draws μ k).map (fun w => w (selk w)) := Measure.le_iff.2 fun B hB => by
    simp only [Measure.smul_apply, smul_eq_mul, Measure.map_apply hkm hB, Measure.map_apply hnm hB]
    exact best_mem_mul_le μ hkn hk hn hties (hkm hB)
  have hi : Integrable u ((n : ℝ≥0∞) • (draws μ k).map fun w => w (selk w)) := by
    have := Measure.isProbabilityMeasure_map (μ := draws μ k) hkm.aemeasurable
    exact (Integrable.of_bound hu.aestronglyMeasurable C (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)).smul_measure (ENNReal.natCast_ne_top n)
  have h := integral_mono_measure hle (.of_forall h0) hi
  rw [integral_smul_measure, integral_smul_measure, integral_map hkm.aemeasurable
    hu.aestronglyMeasurable, integral_map hnm.aemeasurable hu.aestronglyMeasurable] at h
  simpa [value] using h

variable {Ω : Type v} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]

/-- **Choosing the level by ratings of its winners.** At each of `G` levels, `c` independent ratings
in `[0, 1]` have the level's value `f j` as mean. Take a level with the highest total. With probability
at least `1 - 2 * G * exp (-2 * c * ε ^ 2)` it is within `2 * ε` of the best level. -/
public theorem exists_better_le {G c : ℕ} (hc : 0 < c) {Y : Fin G → Fin c → Ω → ℝ} {f : Fin G → ℝ}
    (hY : ∀ j i, Measurable (Y j i)) (h01 : ∀ j i ω, Y j i ω ∈ Icc (0 : ℝ) 1)
    (hind : ∀ j, iIndepFun (Y j) ρ) (hmean : ∀ j i, ∫ ω, Y j i ω ∂ρ = f j) {pick : Ω → Fin G}
    (hpick : ∀ ω j, ∑ i, Y j i ω ≤ ∑ i, Y (pick ω) i ω) {ε : ℝ} (hε : 0 ≤ ε) :
    ρ.real {ω | ∃ j, f (pick ω) + 2 * ε < f j} ≤ 2 * G * Real.exp (-2 * c * ε ^ 2) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hsub : ∀ j i, HasSubgaussianMGF (fun ω => Y j i ω - f j) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) ρ :=
    fun j i => by
      have := hasSubgaussianMGF_of_mem_Icc (μ := ρ) (hY j i).aemeasurable (.of_forall (h01 j i))
      rwa [hmean] at this
  have hexp : -(c * ε) ^ 2 / (2 * ∑ _i : Fin c, (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ)) =
      -2 * c * ε ^ 2 := by
    simp; field_simp
  have hup : ∀ j, ρ.real {ω | c * ε ≤ ∑ i, (Y j i ω - f j)} ≤ Real.exp (-2 * c * ε ^ 2) := fun j => by
    have h1 : iIndepFun (fun i ω => Y j i ω - f j) ρ :=
      (hind j).comp (fun _ y => y - f j) fun _ => by fun_prop
    have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h1 (s := Finset.univ)
      (fun i _ => hsub j i) (ε := c * ε) (by positivity)
    push_cast at h2 hexp
    rwa [hexp] at h2
  have hdn : ∀ j, ρ.real {ω | c * ε ≤ ∑ i, -(Y j i ω - f j)} ≤ Real.exp (-2 * c * ε ^ 2) := fun j => by
    have h1 : iIndepFun (fun i ω => -(Y j i ω - f j)) ρ :=
      (hind j).comp (fun _ y => -(y - f j)) fun _ => by fun_prop
    have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h1 (s := Finset.univ)
      (fun i _ => (hsub j i).neg) (ε := c * ε) (by positivity)
    push_cast at h2 hexp
    rwa [hexp] at h2
  have hcover : {ω | ∃ j, f (pick ω) + 2 * ε < f j} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin G)), ({ω | c * ε ≤ ∑ i, (Y j i ω - f j)} ∪
        {ω | c * ε ≤ ∑ i, -(Y j i ω - f j)}) := by
    rintro ω ⟨j, hj⟩
    simp only [mem_iUnion, mem_union, mem_ofPred_eq, Finset.mem_univ, exists_true_left]
    by_contra hcon
    push Not at hcon
    have h1 := (hcon (pick ω)).1
    have h2 := (hcon j).2
    have h3 := hpick ω j
    simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1 h2
    nlinarith
  refine (measureReal_mono hcover (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j _ =>
      (measureReal_union_le _ _).trans (add_le_add (hup j) (hdn j))).trans ?_))
  simp; apply le_of_eq; ring

/-- **Regret against every number of tries.** Rate `c` winners at each of the numbers of tries
`N 0, …, N (G - 1)` and use the one with the highest total. Compare it with any number of tries `n` that lies
within a factor `r` above some `N j`, for a goal with values in `[0, 1]` and any score that does not tie.
With probability at least `1 - 2 * G * exp (-2 * c * ε ^ 2)`, the best of `n` is worth at most `r`
times the chosen level plus `2 * r * ε`. -/
public theorem rate_and_pick_regret_le {β : Type*} [PartialOrder β] (μ : Measure α) [IsProbabilityMeasure μ]
    {s : α → β} {u : α → ℝ} (hu : Measurable u) (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1)
    (hties : ∀ n, ∀ᵐ w ∂draws μ n, Function.Injective fun i => s (w i))
    {G c : ℕ} (hc : 0 < c) {N : Fin G → ℕ} (hN : ∀ j, 0 < N j)
    {sel : (j : Fin G) → (Fin (N j) → α) → Fin (N j)} (hsel : ∀ j, KeepsBest s (sel j))
    (hselm : ∀ j, Measurable fun w : Fin (N j) → α => w (sel j w)) {Y : Fin G → Fin c → Ω → ℝ}
    (hY : ∀ j i, Measurable (Y j i)) (h01 : ∀ j i ω, Y j i ω ∈ Icc (0 : ℝ) 1)
    (hind : ∀ j, iIndepFun (Y j) ρ) (hmean : ∀ j i, ∫ ω, Y j i ω ∂ρ = value μ (sel j) u)
    {pick : Ω → Fin G} (hpick : ∀ ω j, ∑ i, Y j i ω ≤ ∑ i, Y (pick ω) i ω) {ε : ℝ} (hε : 0 ≤ ε)
    {r : ℝ} (hr : 0 ≤ r) :
    ρ.real {ω | ∃ (n : ℕ) (best : (Fin n → α) → Fin n) (j : Fin G), KeepsBest s best ∧
      (Measurable fun w : Fin n → α => w (best w)) ∧ N j ≤ n ∧ (n : ℝ) ≤ r * N j ∧
      r * value μ (sel (pick ω)) u + 2 * r * ε < value μ best u} ≤
      2 * G * Real.exp (-2 * c * ε ^ 2) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (exists_better_le hc hY h01 hind hmean hpick hε)
  rintro ω ⟨n, best, j, hb, hbm, hjn, hnr, hlt⟩
  refine ⟨j, ?_⟩
  by_contra hcon
  push Not at hcon
  have h := value_mul_le μ hjn (hsel _) hb (hselm _) hbm (hties n) hu h0 h1
  have hv : 0 ≤ value μ (sel j) u := integral_nonneg fun _ => h0 _
  have hNj : (0 : ℝ) < N j := by exact_mod_cast hN j
  have h2 : (N j : ℝ) * value μ best u ≤ N j * (r * value μ (sel j) u) :=
    h.trans (by nlinarith)
  have h3 := le_of_mul_le_mul_left h2 hNj
  nlinarith [mul_le_mul_of_nonneg_left hcon hr]

end Regret

end AISafetyAtlas.Goodhart.PressurePolicy

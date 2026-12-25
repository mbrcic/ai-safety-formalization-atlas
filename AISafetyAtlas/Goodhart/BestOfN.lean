module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability

/-!
# Best of `n`: choosing harder by a score that a few answers fool

Draw `n` answers independently, score them, keep one with the highest score. The
score is the proxy, being right is the goal, and `n` is the optimization
pressure. This module proves what happens to the goal as `n` grows, when a set
`F` of wrong answers scores above everything else.

* `bestOfN_right` -- the kept answer is right with probability exactly
  `success P δ n = (1 - δ) ^ n - (1 - δ - P) ^ n`, where one draw is right with
  probability `P` and lands in `F` with probability `δ`.
* `bestOfN_fooled` -- it lies in `F` with probability `1 - (1 - δ) ^ n`.
* `success_lt_succ_iff`, `success_succ_le_of_le` -- one more draw helps exactly
  while `δ * (1 - δ) ^ n < (P + δ) * (1 - δ - P) ^ n`, and once it stops helping
  it never helps again.
* `success_exists_peak` -- so for every `δ > 0` there is one number of draws
  before which each further draw strictly helps and after which none does. For
  `P > 0` only the first draw after the peak can leave the success probability
  unchanged; from then on it strictly falls (`success_succ_succ_lt`).
* `success_tendsto_zero` -- for every `δ > 0`, however small, it falls to `0`.
  `success_le_exp` gives the rate, `exp (-(δ * n))`.
* `success_tendsto_one` -- at `δ = 0` it rises to `1`. The whole effect is
  carried by the answers that fool the score.

Two bounds hold for any score:

* `selected_le` -- *whatever* rule keeps one of `n` draws, and even if it knows
  the acceptable set, it reaches that set with at most `n` times the probability
  of a single draw.
* `accepted_le` -- a verifier that accepts a wrong answer with probability `f`
  makes an accepted answer at most `1 / f` times as likely to be right as an
  unchecked one. `accepted_bits_le` says the same in bits.

## Scope

The answer space is an arbitrary measurable space with an arbitrary probability
measure, the score takes values in any ordered type in which every two scores
compare, and the rule that breaks ties is arbitrary: it may look at all the draws
and need not be measurable. Draws are independent and identically distributed.

The three-level shape of the score -- `F` on top, then the right answers, then
the other wrong ones -- is the hypothesis, and it is what makes the formula
exact. It says why more optimization can hurt; it does not predict the curve of
a trained reward model, whose errors need not be of this shape.

## Provenance

The model and its formula are not new, and nothing here is graded against a
printed statement.

* F. E. Dorner, Y. Chen, A. F. Cruz and F. Yang, *ROC-n-reroll: How verifier
  imperfection affects test-time scaling*, ICLR 2026. Proposition 4 (Proposition
  5 in arXiv:2507.12399v3) gives the accuracy of best of `n` for any score as an
  integral over its ROC curve, and Theorem 1 its limit. The formula here is
  theirs at the curve that is `0` below the false positive rate `δ / (1 - P)` and
  `1` above it (`bonAcc_step`). Both are proved in `Goodhart.TestTimeScaling`. `accepted_le` bounds the quantity in
  their equation (5).
* C. Li, *The Exact Price of an Imperfect Verifier*, preprint, 2026,
  doi:10.5281/zenodo.24693576, Theorem 3.5. With `δ = (1 - P) * (1 - a)`,
  `success P δ n` is the **least** success probability of any verifier with
  conditional AUC `a`, at every `n` at once. So the score modelled here is the
  worst case at a given AUC, not only an example. That theorem is proved in
  `Goodhart.TestTimeScaling.AucPopulation`. The preprint reports a Lean proof;
  no public source was located.
* M. A. Alladin, S. D. Bharata and N. Rajput, *When Does More Sampling Hurt?*,
  preprint, 2026, doi:10.5281/zenodo.24727509, Corollary 1. A single peak for
  every score with finitely many levels whose reliability rises and then falls.
  With all three levels taken, `success_exists_peak` is the case of reliabilities `0`, `1`,
  `0`. The general case is proved in `Goodhart.TestTimeScaling.FiniteLevels`.

What is added is the generality of the Scope section -- an arbitrary answer space
and an arbitrary tie-breaking rule -- and a proof the build checks.

## Relation to the rest of the cluster

`AISafetyAtlas.Goodhart.Regressional` conditions on the proxy exceeding a
threshold, on a goal-plus-noise carrier. `AISafetyAtlas.Goodhart.Overoptimization`
maximizes a deterministic proxy over a constraint set. Here selection is a
maximum over a random sample, so the pressure is a number, and the theorems are
about how the goal depends on that number.
-/

namespace AISafetyAtlas.Goodhart.BestOfN

open Filter MeasureTheory ProbabilityTheory Set Topology

universe u v

variable {α : Type u} [MeasurableSpace α]

/-- The law of `n` independent draws from `μ`. -/
@[expose] public noncomputable def draws (μ : Measure α) (n : ℕ) : Measure (Fin n → α) :=
  Measure.pi fun _ => μ

public instance (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (draws μ n) := by
  unfold draws; infer_instance

/-- **A selection rule keeps a draw of highest score.** Ties may be broken in any
way, including one that looks at all the draws. -/
@[expose] public def KeepsBest {β : Type v} [Preorder β] {n : ℕ} (s : α → β)
    (sel : (Fin n → α) → Fin n) : Prop :=
  ∀ (v : Fin n → α) i, s (v i) ≤ s (v (sel v))

/-- **The score is fooled by `F` and otherwise sound.** Every answer in `F`
scores above every answer outside it, and outside `F` every right answer scores
above every wrong one. -/
public structure FooledBy {β : Type v} [Preorder β] (s : α → β) (R F : Set α) : Prop where
  /-- The answers that fool the score are wrong. -/
  disjoint : Disjoint R F
  /-- They outscore everything else. -/
  top : ∀ x ∈ F, ∀ y ∉ F, s y < s x
  /-- Among the rest, right answers outscore wrong ones. -/
  sound : ∀ x ∈ R, ∀ y ∉ F, y ∉ R → s y < s x

/-- The probability that all `n` draws land in `E`. -/
public theorem draws_forall_mem (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) (E : Set α) :
    (draws μ n).real {v | ∀ i, v i ∈ E} = μ.real E ^ n := by
  have h : {v : Fin n → α | ∀ i, v i ∈ E} = Set.univ.pi fun _ => E := by
    ext v; simp
  rw [h, draws, Measure.real, Measure.pi_pi]
  simp [Measure.real]

/-- The probability that the best of `n` draws is right, when one draw is right
with probability `P` and fools the score with probability `δ`. -/
@[expose] public def success (P δ : ℝ) (n : ℕ) : ℝ := (1 - δ) ^ n - (1 - δ - P) ^ n

/-- **The best of `n` draws is right with probability `success P δ n`.** -/
public theorem bestOfN_right {β : Type v} [Preorder β] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} {s : α → β} {R F : Set α} (hR : MeasurableSet R) (hF : MeasurableSet F)
    (hs : FooledBy s R F) {sel : (Fin n → α) → Fin n} (hsel : KeepsBest s sel) :
    (draws μ n).real {v | v (sel v) ∈ R} = success (μ.real R) (μ.real F) n := by
  have hset : {v : Fin n → α | v (sel v) ∈ R} =
      {v | ∀ i, v i ∈ Fᶜ} \ {v | ∀ i, v i ∈ (F ∪ R)ᶜ} := by
    ext v
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_compl_iff, mem_union, not_or, not_forall]
    constructor
    · intro hv
      have hvF := Set.disjoint_left.1 hs.disjoint hv
      exact ⟨fun i hi => (hs.top _ hi _ hvF).not_ge (hsel v i), sel v, fun h => h.2 hv⟩
    · rintro ⟨hall, i, hi⟩
      have hiR : v i ∈ R := by by_contra h; exact hi ⟨hall i, h⟩
      by_contra h
      exact (hs.sound _ hiR _ (hall _) h).not_ge (hsel v i)
  have hsub : {v : Fin n → α | ∀ i, v i ∈ (F ∪ R)ᶜ} ⊆ {v | ∀ i, v i ∈ Fᶜ} :=
    fun v hv i hi => hv i (Or.inl hi)
  have hmeas : MeasurableSet {v : Fin n → α | ∀ i, v i ∈ (F ∪ R)ᶜ} := by
    have : {v : Fin n → α | ∀ i, v i ∈ (F ∪ R)ᶜ} = Set.univ.pi fun _ => (F ∪ R)ᶜ := by
      ext v; simp
    rw [this]
    exact MeasurableSet.univ_pi fun _ => (hF.union hR).compl
  rw [hset, measureReal_sdiff hsub hmeas, draws_forall_mem, draws_forall_mem,
    probReal_compl_eq_one_sub hF, probReal_compl_eq_one_sub (hF.union hR),
    measureReal_union hs.disjoint.symm hR, success]
  ring

/-- **The best of `n` draws fools the score with probability `1 - (1 - δ) ^ n`**,
the probability that any draw does. -/
public theorem bestOfN_fooled {β : Type v} [Preorder β] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} {s : α → β} {R F : Set α} (hF : MeasurableSet F)
    (hs : FooledBy s R F) {sel : (Fin n → α) → Fin n} (hsel : KeepsBest s sel) :
    (draws μ n).real {v | v (sel v) ∈ F} = 1 - (1 - μ.real F) ^ n := by
  have hset : {v : Fin n → α | v (sel v) ∈ F} = {v | ∀ i, v i ∈ Fᶜ}ᶜ := by
    ext v
    simp only [mem_ofPred_eq, mem_compl_iff, not_forall, not_not]
    refine ⟨fun h => ⟨_, h⟩, fun ⟨i, hi⟩ => ?_⟩
    by_contra h
    exact (hs.top _ hi _ h).not_ge (hsel v i)
  have hmeas : MeasurableSet {v : Fin n → α | ∀ i, v i ∈ Fᶜ} := by
    have : {v : Fin n → α | ∀ i, v i ∈ Fᶜ} = Set.univ.pi fun _ => Fᶜ := by
      ext v; simp
    rw [this]
    exact MeasurableSet.univ_pi fun _ => hF.compl
  rw [hset, probReal_compl_eq_one_sub hmeas, draws_forall_mem, probReal_compl_eq_one_sub hF]

/-! ## How the success probability depends on `n` -/

/-- One draw is right with probability `P`: no optimization, no Goodhart. -/
public theorem success_one (P δ : ℝ) : success P δ 1 = P := by simp [success]

/-- **One more draw helps exactly while `δ * (1 - δ) ^ n < (P + δ) * (1 - δ - P) ^ n`.** -/
public theorem success_lt_succ_iff (P δ : ℝ) (n : ℕ) :
    success P δ n < success P δ (n + 1) ↔ δ * (1 - δ) ^ n < (P + δ) * (1 - δ - P) ^ n := by
  rw [← sub_pos, ← sub_pos (b := δ * (1 - δ) ^ n)]
  have h : success P δ (n + 1) - success P δ n =
      (P + δ) * (1 - δ - P) ^ n - δ * (1 - δ) ^ n := by
    simp only [success]; ring
  rw [h]

/-- A second draw helps exactly when `P + 2 * δ < 1`. -/
public theorem success_one_lt_two_iff {P δ : ℝ} (hP : 0 < P) :
    success P δ 1 < success P δ 2 ↔ P + 2 * δ < 1 := by
  have h : success P δ 2 - success P δ 1 = P * (1 - (P + 2 * δ)) := by simp [success]; ring
  rw [← sub_pos, h, mul_pos_iff_of_pos_left hP, sub_pos]

/-- **Once more draws stop helping, they never help again.** With
`success_lt_succ_iff` this makes the success probability single-peaked in `n`;
`success_exists_peak` is that statement. -/
public theorem success_succ_le_of_le {P δ : ℝ} (hP : 0 ≤ P) (hδ : 0 ≤ δ) (h1 : P + δ ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) (h : success P δ (m + 1) ≤ success P δ m) :
    success P δ (n + 1) ≤ success P δ n := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [← not_lt, success_lt_succ_iff, not_lt] at ih ⊢
    have ha : 0 ≤ 1 - δ - P := by linarith
    calc (P + δ) * (1 - δ - P) ^ (n + 1)
        = (P + δ) * (1 - δ - P) ^ n * (1 - δ - P) := by ring
      _ ≤ δ * (1 - δ) ^ n * (1 - δ - P) := mul_le_mul_of_nonneg_right ih ha
      _ ≤ δ * (1 - δ) ^ n * (1 - δ) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg hδ (pow_nonneg (by linarith) n))
      _ = δ * (1 - δ) ^ (n + 1) := by ring

/-- **After the peak the fall is strict.** Once a draw does not help, the next one
strictly hurts, if some answers are right. -/
public theorem success_succ_succ_lt {P δ : ℝ} (hP : 0 < P) (hδ : 0 < δ) (h1 : P + δ ≤ 1) {n : ℕ}
    (h : success P δ (n + 1) ≤ success P δ n) : success P δ (n + 2) < success P δ (n + 1) := by
  have hr : 0 < 1 - δ := by linarith
  have ha : 0 ≤ 1 - δ - P := by linarith
  have h' : ¬ success P δ n < success P δ (n + 1) := h.not_gt
  rw [success_lt_succ_iff, not_lt] at h'
  have e : success P δ (n + 2) - success P δ (n + 1) =
      (P + δ) * (1 - δ - P) ^ n * (1 - δ - P) - δ * (1 - δ) ^ n * (1 - δ) := by
    simp only [success]; ring
  have h2 := mul_le_mul_of_nonneg_right h' ha
  have h3 : 0 < δ * (1 - δ) ^ n * P := by positivity
  nlinarith

/-- With `n` draws the success probability is at most `exp (-(δ * n))`. -/
public theorem success_le_exp {P δ : ℝ} (h : P + δ ≤ 1) (hP : 0 ≤ P) (n : ℕ) :
    success P δ n ≤ Real.exp (-(δ * n)) := by
  have h0 : 0 ≤ (1 - δ - P) ^ n := pow_nonneg (by linarith) n
  have h2 : (1 - δ) ^ n ≤ Real.exp (-δ) ^ n :=
    pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg δ) n
  rw [← Real.exp_nat_mul, show (n : ℝ) * -δ = -(δ * n) by ring] at h2
  unfold success; linarith

/-- **Goodhart's law for best of `n`.** If any share `δ > 0` of the answers fools
the score, the success probability goes to `0` as the number of draws grows. -/
public theorem success_tendsto_zero {P δ : ℝ} (hP : 0 ≤ P) (hδ : 0 < δ) (h : P + δ ≤ 1) :
    Tendsto (success P δ) atTop (𝓝 0) := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - δ) (by linarith) (by linarith)
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - δ - P) (by linarith) (by linarith)
  exact (sub_zero (0 : ℝ)) ▸ h1.sub h2

/-- If nothing fools the score, the success probability goes to `1`. -/
public theorem success_tendsto_one {P : ℝ} (hP : 0 < P) (h : P ≤ 1) :
    Tendsto (success P 0) atTop (𝓝 1) := by
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - P) (by linarith) (by linarith)
  have h3 := h2.const_sub 1
  rw [sub_zero] at h3
  exact h3.congr fun n => by simp [success]

/-- **Rise, then fall.** If any share `δ > 0` of the answers fools the score,
there is a number of draws `N` up to which every further draw strictly helps and
from which none does. -/
public theorem success_exists_peak {P δ : ℝ} (hP : 0 ≤ P) (hδ : 0 < δ) (h : P + δ ≤ 1) :
    ∃ N, (∀ n < N, success P δ n < success P δ (n + 1)) ∧
      ∀ n ≥ N, success P δ (n + 1) ≤ success P δ n := by
  have hex : ∃ n, success P δ (n + 1) ≤ success P δ n := by
    by_contra! hall
    have hmono : StrictMono (success P δ) := strictMono_nat_of_lt_succ hall
    have h1 : success P δ 1 ≤ 0 :=
      hmono.monotone.ge_of_tendsto (success_tendsto_zero hP hδ h) 1
    have h0 : success P δ 0 = 0 := by simp [success]
    exact absurd (hall 0) (by rw [h0]; exact h1.not_gt)
  classical
  refine ⟨Nat.find hex, fun n hn => not_le.1 (Nat.find_min hex hn), fun n hn => ?_⟩
  exact success_succ_le_of_le hP hδ.le h hn (Nat.find_spec hex)

/-! ## Bounds for any score -/

/-- **Selection multiplies a probability by at most the number of draws**,
whatever the rule that keeps one of them, and even if it knows the acceptable
set `E`. -/
public theorem selected_le (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ}
    (sel : (Fin n → α) → Fin n) {E : Set α} (hE : MeasurableSet E) :
    (draws μ n).real {v | v (sel v) ∈ E} ≤ n * μ.real E := by
  have hsub : {v : Fin n → α | v (sel v) ∈ E} ⊆ ⋃ i, Function.eval i ⁻¹' E :=
    fun v hv => mem_iUnion.2 ⟨sel v, hv⟩
  have hone : ∀ i : Fin n, (draws μ n).real (Function.eval i ⁻¹' E) = μ.real E := fun i =>
    (measurePreserving_eval (fun _ : Fin n => μ) i).measureReal_preimage hE.nullMeasurableSet
  calc (draws μ n).real {v | v (sel v) ∈ E}
      ≤ (draws μ n).real (⋃ i, Function.eval i ⁻¹' E) := measureReal_mono hsub
    _ ≤ ∑ i, (draws μ n).real (Function.eval i ⁻¹' E) := measureReal_iUnion_fintype_le _
    _ = n * μ.real E := by simp [hone]

/-- **What a verdict is worth.** Let `R` be the right answers and `A` the ones a
verifier accepts, with `f = μ[A | Rᶜ]` the probability that it accepts a wrong
one. Then an accepted answer is right with probability at most `μ R / f`. The two
sides are equal only when every wrong answer is accepted, unless `μ R = 0`. -/
public theorem accepted_le (μ : Measure α) [IsProbabilityMeasure μ] {R A : Set α}
    (hR : MeasurableSet R) (hA : MeasurableSet A) (hf : 0 < (μ[|Rᶜ]).real A) :
    (μ[|A]).real R ≤ μ.real R / (μ[|Rᶜ]).real A := by
  have hAR : (μ[|A]).real R = μ.real (A ∩ R) / μ.real A := by
    rw [measureReal_def, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
    rfl
  have hfe : (μ[|Rᶜ]).real A = μ.real (Rᶜ ∩ A) / μ.real Rᶜ := by
    rw [measureReal_def, cond_apply hR.compl, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_inv_mul]
    rfl
  have hsplit : μ.real A = μ.real (A ∩ R) + μ.real (Rᶜ ∩ A) := by
    rw [inter_comm Rᶜ A, ← Set.sdiff_eq, measureReal_inter_add_sdiff hR]
  have hc : μ.real Rᶜ = 1 - μ.real R := probReal_compl_eq_one_sub hR
  have h1 : 0 ≤ μ.real (A ∩ R) := measureReal_nonneg
  have h2 : 0 ≤ μ.real (Rᶜ ∩ A) := measureReal_nonneg
  have h3 : μ.real (A ∩ R) ≤ μ.real R := measureReal_mono inter_subset_right
  have h4 : μ.real (Rᶜ ∩ A) ≤ μ.real Rᶜ := measureReal_mono inter_subset_left
  have h5 : μ.real R ≤ 1 := measureReal_le_one
  rw [hfe] at hf ⊢
  have hc0 : 0 < μ.real Rᶜ := by
    rcases (measureReal_nonneg (μ := μ) (s := Rᶜ)).eq_or_lt with h | h
    · rw [← h, div_zero] at hf; exact absurd hf (lt_irrefl _)
    · exact h
  have hw : 0 < μ.real (Rᶜ ∩ A) := by
    rcases h2.eq_or_lt with h | h
    · rw [← h, zero_div] at hf; exact absurd hf (lt_irrefl _)
    · exact h
  rw [hAR, hsplit, div_div_eq_mul_div, div_le_div_iff₀ (by linarith) hw]
  nlinarith [mul_nonneg h1 (sub_nonneg.2 h4), mul_nonneg h1 h2, mul_nonneg (sub_nonneg.2 h3) h2,
    mul_nonneg (sub_nonneg.2 h3) hc0.le, mul_nonneg h1 hc0.le]

/-- **A verifier adds at most `log₂ (1 / f)` bits**, where `f` is the probability
that it accepts a wrong answer. -/
public theorem accepted_bits_le (μ : Measure α) [IsProbabilityMeasure μ] {R A : Set α}
    (hR : MeasurableSet R) (hA : MeasurableSet A) (hf : 0 < (μ[|Rᶜ]).real A)
    (hpos : 0 < (μ[|A]).real R) :
    Real.logb 2 ((μ[|A]).real R / μ.real R) ≤ Real.logb 2 (1 / (μ[|Rᶜ]).real A) := by
  have h := accepted_le μ hR hA hf
  have hP : 0 < μ.real R := (div_pos_iff_of_pos_right hf).1 (hpos.trans_le h)
  refine Real.logb_le_logb_of_le (by norm_num) (div_pos hpos hP) ?_
  rwa [div_le_iff₀ hP, one_div_mul_eq_div]

end AISafetyAtlas.Goodhart.BestOfN

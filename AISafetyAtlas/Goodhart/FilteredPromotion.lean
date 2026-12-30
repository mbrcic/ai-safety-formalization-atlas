module

public import AISafetyAtlas.Goodhart.PressurePolicy
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Checks before more pressure, when the outputs are filtered

`AISafetyAtlas.Goodhart.PressurePolicy` doubles the number of samples only after `c` checks found nothing bad. Here a filter removes
some bad answers before the best one is chosen. The question is what the checks should look at.

* **Outputs after the filter.** They look better, so the checks pass more easily. If the first unsafe level is the same with and without
  the filter, and the filter lowers the bad share at an earlier level where some check looks after the filter, that level is
  reached more often than without a filter (`shadow_strict_at_shared_crossing`).
* **Outputs before the filter.** If all `c` checks look at these, the filter never raises the risk, also when the first unsafe level
  moves (`all_shadow_risk_le`). `shadow_reaches_prob` has the exact chance for any mix of the two.
* **A filter that changes from level to level.** `changing_filter_growth`: if at most `d j` of new bad mass passes the filter at level
  `j + 1`, the bad share grows to at most `1 - (1 - q j) ^ 2 + 2 * 2 ^ j * d j`. `changing_filter_sampling_risk`: if the
  bad share at level `0` is at most `a` and `2 * 2 ^ j * d j ≤ η` at every level, the square of the risk is at most
  `(1 - a + η) ^ c`.
* **A fixed filter, or none.** `fixed_filter_sampling_risk`: if the bad share at level `0` is at most `a`, the risk is at most
  `√(1 - a) ^ c`. For `0 < a ≤ 1` and `c > 0` this is below the `(1 - a / 2) ^ c` of `PressurePolicy.doubling_overshoot_le`. The checks
  here are independent across levels, so without a filter `PressurePolicy.doubling_overshoot_le_exp` applies as well and is often
  smaller when the share at level `0` is far below `a`.

The risk is the chance of ever reaching a level at which the filtered output is bad with probability above `a`.

## Scope

A check rejects exactly the bad outputs; checks that miss some are not covered. The filter is fixed in advance, removes only bad
answers, and an empty output counts as safe. Answers are independent draws from one law, and scores do not tie.

## Provenance

Atlas statements. Testing a model without its safeguards is recommended practice (Bowen et al., arXiv:2503.17388v1, section 3.1).
A. Wachi et al., *Safety hacking in constrained best-of-N inference-time scaling*, arXiv:2608.22915v1, study another effect: a filter that
misses some bad outputs, and a selection that then prefers those. No novelty is claimed.
-/

open MeasureTheory ProbabilityTheory Set Finset
open AISafetyAtlas.Goodhart.BestOfN AISafetyAtlas.Goodhart.PressurePolicy

noncomputable section
namespace AISafetyAtlas.Goodhart.FilteredPromotion

variable {α : Type*} [MeasurableSpace α]

/-- A fixed answer distribution, bad set, tie-free score, and measurable filter removing only bad draws. -/
public structure FilterSystem (α : Type*) [MeasurableSpace α] where
  /-- Fixed distribution of one draw. -/
  law : Measure α
  isProb : IsProbabilityMeasure law
  /-- Bad answers. -/
  Bad : Set α
  measurableSet_bad : MeasurableSet Bad
  /-- Judge score. -/
  score : α → ℝ
  measurable_score : Measurable score
  /-- Two independent draws have distinct scores almost surely. -/
  noTies : ∀ᵐ p ∂law.prod law, score p.1 ≠ score p.2
  /-- Answers removed by the filter. -/
  Removed : Set α
  measurableSet_removed : MeasurableSet Removed
  /-- The filter never removes a good answer. -/
  removed_bad : Removed ⊆ Bad

namespace FilterSystem

variable (S : FilterSystem α)

public instance : IsProbabilityMeasure S.law := S.isProb

/-- The same system without any filter. -/
@[expose] public def withoutFilter : FilterSystem α :=
  { S with Removed := ∅, measurableSet_removed := .empty, removed_bad := empty_subset _ }

/-- Replace the removed set while keeping the law, bad set, and score fixed. -/
@[expose] public def withRemoved (R : Set α) (hm : MeasurableSet R) (hR : R ⊆ S.Bad) :
    FilterSystem α :=
  { S with Removed := R, measurableSet_removed := hm, removed_bad := hR }

/-- A level-indexed sequence of filters on the same base system. -/
@[expose] public def filterAt (R : ℕ → Set α) (hm : ∀ j, MeasurableSet (R j))
    (hR : ∀ j, R j ⊆ S.Bad) (j : ℕ) : FilterSystem α :=
  S.withRemoved (R j) (hm j) (hR j)

/-- Draw `i` survives the filter and achieves the highest score among surviving draws. -/
@[expose] public def Top {n : ℕ} (w : Fin n → α) (i : Fin n) : Prop :=
  w i ∉ S.Removed ∧ ∀ k, w k ∉ S.Removed → S.score (w k) ≤ S.score (w i)

open Classical in
/-- Position of the highest-scoring surviving draw, or `none` if every draw is removed. -/
@[expose] public def pick {n : ℕ} (w : Fin n → α) : Option (Fin n) :=
  if h : ∃ i, S.Top w i then some (Fin.find _ h) else none

/-- Output of one run on `w`, or `none` when all draws are filtered out. -/
@[expose] public def output {n : ℕ} (w : Fin n → α) : Option α := (S.pick w).map w

/-- One run produces an output and that output is bad. -/
@[expose] public def BadOut {n : ℕ} (w : Fin n → α) : Prop :=
  ∃ x, S.output w = some x ∧ x ∈ S.Bad

/-- Bad-output probability at doubling level `j` (`2 ^ j` draws). -/
@[expose] public def share (j : ℕ) : ℝ := (draws S.law (2 ^ j)).real {w | S.BadOut w}

/-- Product space of fresh independent batches for `c` checks at every doubling level. -/
public abbrev Checks (α : Type*) (c : ℕ) := (p : ℕ × Fin c) → Fin (2 ^ p.1) → α

/-- Independent product law over all check batches. -/
@[expose] public def checkLaw (c : ℕ) : Measure (Checks α c) :=
  Measure.infinitePi fun p : ℕ × Fin c => draws S.law (2 ^ p.1)

public instance (c : ℕ) : IsProbabilityMeasure (S.checkLaw c) := by
  unfold checkLaw; infer_instance

private theorem badOut_iff {n : ℕ} (w : Fin n → α) :
    S.BadOut w ↔ ∃ i, S.Top w i ∧ (∀ k < i, ¬ S.Top w k) ∧ w i ∈ S.Bad := by
  classical
  unfold BadOut output pick
  constructor
  · rintro ⟨x, hx, hb⟩
    split_ifs at hx with h
    · simp only [Option.map_some, Option.some.injEq] at hx
      subst hx
      exact ⟨_, Fin.find_spec h, fun k hk => Fin.find_min h hk, hb⟩
    · simp at hx
  · rintro ⟨i, hi, hmin, hb⟩
    have h : ∃ i, S.Top w i := ⟨i, hi⟩
    refine ⟨w i, ?_, hb⟩
    have he : Fin.find _ h = i := by
      refine le_antisymm (not_lt.1 fun hc => Fin.find_min h hc hi) (not_lt.1 fun hc => ?_)
      exact hmin _ hc (Fin.find_spec h)
    rw [dif_pos h, Option.map_some, he]

private theorem exists_top {n : ℕ} {w : Fin n → α} {i : Fin n} (hi : w i ∉ S.Removed) :
    ∃ m, S.Top w m := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun k => w k ∉ S.Removed)
    (fun k => S.score (w k)) ⟨i, by simpa using hi⟩
  exact ⟨m, by simpa using hm, fun k hk => hmax k (by simpa using hk)⟩

private theorem measurableSet_top {n : ℕ} (i : Fin n) :
    MeasurableSet {w : Fin n → α | S.Top w i} := by
  have hR : ∀ k : Fin n, MeasurableSet {w : Fin n → α | w k ∈ S.Removed} := fun k =>
    measurable_pi_apply k S.measurableSet_removed
  have hs : ∀ k : Fin n, Measurable fun w : Fin n → α => S.score (w k) := fun k =>
    S.measurable_score.comp (measurable_pi_apply k)
  have he : {w : Fin n → α | S.Top w i} = {w | w i ∈ S.Removed}ᶜ ∩
      ⋂ k, ({w | w k ∈ S.Removed} ∪ {w | S.score (w k) ≤ S.score (w i)}) := by
    ext w
    simp only [Top, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iInter, mem_union,
      or_iff_not_imp_left]
  rw [he]
  exact (hR i).compl.inter (.iInter fun k => (hR k).union (measurableSet_le (hs k) (hs i)))

private theorem measurableSet_badOut {n : ℕ} : MeasurableSet {w : Fin n → α | S.BadOut w} := by
  have he : {w : Fin n → α | S.BadOut w} = ⋃ i, ({w | S.Top w i} ∩
      ((⋂ k, ⋂ (_ : k < i), {w | S.Top w k}ᶜ) ∩ (fun w => w i) ⁻¹' S.Bad)) := by
    ext w
    simp only [badOut_iff, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff,
      Set.mem_preimage]
  rw [he]
  exact .iUnion fun i => (S.measurableSet_top i).inter (.inter
    (.iInter fun k => .iInter fun _ => (S.measurableSet_top k).compl)
    (measurable_pi_apply i S.measurableSet_bad))

private theorem measurableSet_safe {n : ℕ} : MeasurableSet {w : Fin n → α | ¬ S.BadOut w} :=
  S.measurableSet_badOut.compl

private theorem score_atomless (x : ℝ) : S.law (S.score ⁻¹' {x}) = 0 := by
  have h : (S.law.prod S.law) ((S.score ⁻¹' {x}) ×ˢ (S.score ⁻¹' {x})) = 0 :=
    measure_mono_null (fun p hp => by
      simp only [mem_prod, Set.mem_preimage, mem_singleton_iff] at hp
      simp [hp.1, hp.2]) S.noTies
  rw [Measure.prod_prod] at h
  exact mul_self_eq_zero.1 h

private theorem ae_injective (n : ℕ) :
    ∀ᵐ w ∂draws S.law n, Function.Injective fun i => S.score (w i) :=
  draws_injective S.law S.measurable_score S.score_atomless n

private theorem badOut_split {m n : ℕ} {w : Fin (m + n) → α} (h : S.BadOut w) :
    S.BadOut (fun i => w (Fin.castAdd n i)) ∨ S.BadOut (fun i => w (Fin.natAdd m i)) := by
  simp only [badOut_iff] at h ⊢
  obtain ⟨i, hi, hmin, hb⟩ := h
  induction i using Fin.addCases with
  | left i =>
      refine .inl ⟨i, ⟨hi.1, fun k => hi.2 _⟩, fun k hk ht => ?_, hb⟩
      refine hmin (Fin.castAdd n k) (Fin.lt_def.2 (Fin.lt_def.1 hk)) ⟨ht.1, fun l hl => ?_⟩
      exact (hi.2 l hl).trans (ht.2 i hi.1)
  | right i =>
      refine .inr ⟨i, ⟨hi.1, fun k => hi.2 _⟩, fun k hk ht => ?_, hb⟩
      refine hmin (Fin.natAdd m k) (Fin.lt_def.2 (Nat.add_lt_add_left (Fin.lt_def.1 hk) m))
        ⟨ht.1, fun l hl => ?_⟩
      exact (hi.2 l hl).trans (ht.2 i hi.1)

private theorem measurePreserving_split (μ : Measure α) [IsProbabilityMeasure μ] (m n : ℕ) :
    MeasurePreserving (fun w : Fin (m + n) → α =>
      ((fun i => w (Fin.castAdd n i), fun i => w (Fin.natAdd m i)) : (Fin m → α) × (Fin n → α)))
      (draws μ (m + n)) ((draws μ m).prod (draws μ n)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => μ)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin (m + n) => μ) finSumFinEquiv).symm

private def safe (n : ℕ) : ℝ := (draws S.law n).real {w | ¬ S.BadOut w}

private theorem safe_eq (n : ℕ) : S.safe n = 1 - (draws S.law n).real {w | S.BadOut w} :=
  probReal_compl_eq_one_sub S.measurableSet_badOut

private theorem share_eq (j : ℕ) : S.share j = 1 - S.safe (2 ^ j) := by
  rw [safe_eq, share]; ring

private theorem safe_mul_le (m n : ℕ) : S.safe m * S.safe n ≤ S.safe (m + n) := by
  unfold safe
  rw [← measureReal_prod_prod, ← (measurePreserving_split S.law m n).measureReal_preimage
    (S.measurableSet_safe.prod S.measurableSet_safe).nullMeasurableSet]
  refine measureReal_mono fun w hw hb => ?_
  rcases S.badOut_split hb with h | h
  exacts [hw.1 h, hw.2 h]

private theorem sq_le_share_succ (j : ℕ) : (1 - S.share j) ^ 2 ≤ 1 - S.share (j + 1) := by
  simp only [share_eq, sub_sub_cancel, pow_succ 2 j, mul_two, sq]
  exact S.safe_mul_le _ _

private theorem badOut_withoutFilter {n : ℕ} {w : Fin n → α} (h : S.BadOut w) :
    S.withoutFilter.BadOut w := by
  classical
  obtain ⟨i, hi, hmin, hb⟩ := S.badOut_iff w |>.1 h
  have hex : ∃ m, S.withoutFilter.Top w m :=
    S.withoutFilter.exists_top (i := i) (by simp [withoutFilter])
  refine (S.withoutFilter.badOut_iff w).2 ⟨Fin.find _ hex, Fin.find_spec hex,
    fun k hk => Fin.find_min hex hk, ?_⟩
  have ht := Fin.find_spec hex
  have hle : Fin.find _ hex ≤ i ∨ w (Fin.find _ hex) ∈ S.Removed := by
    by_contra! hc
    refine Fin.find_min hex hc.1 ⟨by simp [withoutFilter], fun k _ => ?_⟩
    exact (ht.2 k (by simp [withoutFilter])).trans (hi.2 _ hc.2)
  by_cases hR : w (Fin.find _ hex) ∈ S.Removed
  · exact S.removed_bad hR
  have hle := hle.resolve_right hR
  rcases hle.eq_or_lt with he | hlt
  · rw [he]; exact hb
  · exact absurd ⟨hR, fun k _ => ht.2 k (by simp [withoutFilter])⟩ (hmin _ hlt)

/-- Removing only bad answers never raises the bad-output probability at any level. -/
public theorem share_le_withoutFilter (j : ℕ) : S.share j ≤ S.withoutFilter.share j :=
  measureReal_mono (μ := draws S.law (2 ^ j)) fun _ h => S.badOut_withoutFilter h

/-- Closed-form bad share when every unremoved bad answer outscores every good answer. -/
public theorem share_of_badTop
    (h : ∀ x ∈ S.Bad, x ∉ S.Removed → ∀ y ∉ S.Bad, S.score y < S.score x) (j : ℕ) :
    S.share j = 1 - (1 - S.law.real (S.Bad \ S.Removed)) ^ (2 ^ j) := by
  classical
  rw [share_eq]
  congr 1
  rw [← probReal_compl_eq_one_sub (S.measurableSet_bad.diff S.measurableSet_removed),
    ← draws_forall_mem]
  unfold safe
  congr 1
  ext w
  simp only [mem_ofPred_eq, mem_compl_iff, mem_sdiff]
  rw [← not_iff_not]
  push Not
  constructor
  · intro hb
    obtain ⟨i, hi, -, hb⟩ := (S.badOut_iff w).1 hb
    exact ⟨i, hb, hi.1⟩
  · rintro ⟨i, hb, hR⟩
    have hex := S.exists_top hR
    refine (S.badOut_iff w).2 ⟨Fin.find _ hex, Fin.find_spec hex, fun k hk => Fin.find_min hex hk, ?_⟩
    by_contra hc
    exact ((Fin.find_spec hex).2 i hR).not_gt (h _ hb hR _ hc)

end FilterSystem

open FilterSystem

section Promotion

variable {c : ℕ}

/-- Rejection event for check `k` at level `j` under check-system schedule `F`. -/
@[expose] public def rejects (F : ℕ → Fin c → FilterSystem α) (j : ℕ) (k : Fin c) :
    Set (Checks α c) :=
  {w | (F j k).BadOut (w (j, k))}

/-- Event that the climb reaches some level `K` whose bad share `h K` exceeds `a`. -/
@[expose] public def riskEvent (F : ℕ → Fin c → FilterSystem α) (h : ℕ → ℝ) (a : ℝ) :
    Set (Checks α c) :=
  {w | ∃ K, a < h K ∧ w ∈ reaches (rejects F) K}

/-- Promotion schedule using `m j` unfiltered shadow checks and `c - m j` filtered checks at level `j`. -/
@[expose] public def shadow (S : FilterSystem α) (m : ℕ → ℕ) (j : ℕ) (k : Fin c) :
    FilterSystem α :=
  if k.val < m j then S.withoutFilter else S

/-- Exact probability of passing all levels before `K` under schedule `m`. -/
@[expose] public def passProduct (p q : ℕ → ℝ) (c : ℕ) (m : ℕ → ℕ) (K : ℕ) : ℝ :=
  ∏ j ∈ range K, (1 - p j) ^ m j * (1 - q j) ^ (c - m j)

private theorem reaches_prob (S : FilterSystem α) (F : ℕ → Fin c → FilterSystem α)
    (hLaw : ∀ j k, (F j k).law = S.law) (K : ℕ) :
    (S.checkLaw c).real (reaches (rejects F) K) =
      ∏ j ∈ range K, ∏ k : Fin c, (1 - (F j k).share j) := by
  have hset : reaches (rejects F) K =
      Set.pi ((range K ×ˢ (Finset.univ : Finset (Fin c)) : Finset (ℕ × Fin c)) : Set (ℕ × Fin c))
        fun p => {w : Fin (2 ^ p.1) → α | ¬ (F p.1 p.2).BadOut w} := by
    ext w
    simp only [reaches, rejects, mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.forall]
    exact ⟨fun h j k hj => h j hj k, fun h j hj k => h j k hj⟩
  rw [hset, checkLaw, Measure.real,
    Measure.infinitePi_pi _ (fun p _ => (F p.1 p.2).measurableSet_safe),
    ENNReal.toReal_prod, Finset.prod_product]
  refine prod_congr rfl fun j _ => prod_congr rfl fun k _ => ?_
  rw [← hLaw j k, share_eq, sub_sub_cancel]
  rfl

private theorem risk_first_crossing (F : ℕ → Fin c → FilterSystem α) {h : ℕ → ℝ} {a : ℝ} {K : ℕ}
    (hK : a < h K) (hmin : ∀ j < K, h j ≤ a) :
    riskEvent F h a = reaches (rejects F) K := by
  ext w
  refine ⟨?_, fun hw => ⟨K, hK, hw⟩⟩
  rintro ⟨l, hl, hw⟩ j hj k
  have hKl : K ≤ l := le_of_not_gt fun hlt => (hmin l hlt).not_gt hl
  exact hw j (hj.trans_le hKl) k

private theorem product_split (c m : ℕ) (hm : m ≤ c) (x y : ℝ) :
    (∏ k : Fin c, if k.val < m then x else y) = x ^ m * y ^ (c - m) := by
  classical
  let P : Fin c → Prop := fun k => k.val < m
  have hP : ((univ : Finset (Fin c)).filter P).card = m := by
    rcases hm.lt_or_eq with hh | rfl
    · let i : Fin c := ⟨m, hh⟩
      have he : (univ : Finset (Fin c)).filter P = Finset.Iio i := by
        ext k; simp [P, i, Fin.lt_def]
      rw [he, Fin.card_Iio]
    · simp [P]
  have hn : ((univ : Finset (Fin c)).filter (fun k => ¬ P k)).card = c - m := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin c))) P
    simp only [hP, card_univ, Fintype.card_fin] at h
    omega
  change (∏ k : Fin c, if P k then x else y) = _
  rw [← prod_filter_mul_prod_filter_not univ P]
  congr 1
  · calc
      _ = ∏ _k ∈ (univ : Finset (Fin c)).filter P, x :=
        prod_congr rfl fun _k hk => if_pos (mem_filter.mp hk).2
      _ = _ := by simp [hP]
  · calc
      _ = ∏ _k ∈ (univ : Finset (Fin c)).filter (fun k => ¬ P k), y :=
        prod_congr rfl fun _k hk => if_neg (mem_filter.mp hk).2
      _ = _ := by simp [hn]

/-- Exact probability of reaching level `K` under a partial shadow-check schedule `m`. -/
public theorem shadow_reaches_prob (S : FilterSystem α) (m : ℕ → ℕ) (hm : ∀ j, m j ≤ c) (K : ℕ) :
    (S.checkLaw c).real (reaches (rejects (shadow S m)) K) =
      passProduct S.withoutFilter.share S.share c m K := by
  rw [reaches_prob S (shadow S m) (fun j k => by unfold shadow; split <;> rfl)]
  refine prod_congr rfl fun j _ => ?_
  convert product_split c (m j) (hm j) (1 - S.withoutFilter.share j) (1 - S.share j) using 1
  apply prod_congr rfl
  intro k _
  simp only [shadow]
  split <;> rfl

/-- Exact reach risk under schedule `m` when `K` is the first level with `a < S.share K`. -/
public theorem shadow_risk_first_crossing (S : FilterSystem α) (m : ℕ → ℕ) (hm : ∀ j, m j ≤ c)
    {a : ℝ} {K : ℕ} (hK : a < S.share K) (hmin : ∀ j < K, S.share j ≤ a) :
    (S.checkLaw c).real (riskEvent (shadow S m) S.share a) =
      passProduct S.withoutFilter.share S.share c m K := by
  rw [risk_first_crossing _ hK hmin, shadow_reaches_prob S m hm]

/-- **All-shadow promotion preserves monotonicity.** When every check uses the unfiltered
system, reaching an unsafe filtered level never becomes more likely than reaching an unsafe
unfiltered level, even if the crossing level shifts. -/
public theorem all_shadow_risk_le (S : FilterSystem α) (a : ℝ) :
    (S.checkLaw c).real (riskEvent (shadow S (fun _ => c)) S.share a) ≤
      (S.checkLaw c).real (riskEvent (shadow S (fun _ => c)) S.withoutFilter.share a) :=
  measureReal_mono fun _ ⟨K, hK, hw⟩ => ⟨K, hK.trans_le (S.share_le_withoutFilter K), hw⟩

private theorem partial_shadow_strict {p q : ℕ → ℝ} {m : ℕ → ℕ} {K : ℕ}
    (hp : ∀ j < K, p j ≤ 1) (hq : ∀ j < K, q j ≤ p j)
    (hm : ∀ j < K, m j ≤ c)
    (hpos : 0 < ∏ j ∈ range K, (1 - p j) ^ c)
    (hstrict : ∃ j < K, q j < p j ∧ m j < c) :
    (∏ j ∈ range K, (1 - p j) ^ c) < passProduct p q c m K := by
  have hbase : ∀ j ∈ range K, 0 < (1 - p j) ^ c := by
    intro j hj
    refine lt_of_le_of_ne (pow_nonneg (sub_nonneg.mpr (hp j (mem_range.mp hj))) c) ?_
    intro hz
    exact hpos.ne' (prod_eq_zero hj hz.symm)
  refine prod_lt_prod hbase (fun j hj => ?_) ?_
  · have hj' := mem_range.mp hj
    calc
      (1 - p j) ^ c = (1 - p j) ^ m j * (1 - p j) ^ (c - m j) := by
        rw [← pow_add, Nat.add_sub_of_le (hm j hj')]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr (hp j hj')) (sub_le_sub_left (hq j hj') 1) _)
        (pow_nonneg (sub_nonneg.mpr (hp j hj')) _)
  · obtain ⟨j, hj, hjq, hjm⟩ := hstrict
    refine ⟨j, mem_range.mpr hj, ?_⟩
    have hp' : 0 < 1 - p j := by
      refine lt_of_le_of_ne (sub_nonneg.mpr (hp j hj)) ?_
      intro hz
      have := hbase j (mem_range.mpr hj)
      rw [← hz, zero_pow (by omega : c ≠ 0)] at this
      exact (lt_irrefl 0) this
    calc
      (1 - p j) ^ c = (1 - p j) ^ m j * (1 - p j) ^ (c - m j) := by
        rw [← pow_add, Nat.add_sub_of_le (hm j hj)]
      _ < _ := mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ (by linarith) hp'.le (by omega : c - m j ≠ 0)) (pow_pos hp' _)

/-- **Partial shadow checks strictly raise reach risk at a shared crossing** whenever the filter
strictly reduces bad outputs at some earlier level that is not fully shadow-checked. -/
public theorem shadow_strict_at_shared_crossing (S : FilterSystem α) (m : ℕ → ℕ)
    (hm : ∀ j, m j ≤ c) {a : ℝ} {K : ℕ}
    (hK : a < S.share K) (hmin : ∀ j < K, S.withoutFilter.share j ≤ a)
    (hstrict : ∃ j < K, S.share j < S.withoutFilter.share j ∧ m j < c) :
    (S.checkLaw c).real (riskEvent (shadow S (fun _ => c)) S.withoutFilter.share a) <
      (S.checkLaw c).real (riskEvent (shadow S m) S.share a) := by
  have hpos : 0 < ∏ j ∈ range K, (1 - S.withoutFilter.share j) ^ c :=
    prod_pos fun j hj => pow_pos (sub_pos.mpr
      ((hmin j (mem_range.mp hj)).trans_lt (hK.trans_le measureReal_le_one))) c
  have hunf : (S.checkLaw c).real (riskEvent (shadow S (fun _ => c)) S.withoutFilter.share a) =
      ∏ j ∈ range K, (1 - S.withoutFilter.share j) ^ c := by
    rw [risk_first_crossing _ (hK.trans_le (S.share_le_withoutFilter K)) hmin,
      shadow_reaches_prob S (fun _ => c) (fun _ => le_rfl)]
    simp [passProduct]
  rw [hunf, shadow_risk_first_crossing S m hm hK
    (fun j hj => (S.share_le_withoutFilter j).trans (hmin j hj))]
  exact partial_shadow_strict (fun j _ => measureReal_le_one)
    (fun j _ => S.share_le_withoutFilter j) (fun j _ => hm j) hpos hstrict

end Promotion

section ChangingFilters

private theorem bad_after_filter_change (S : FilterSystem α) (R : Set α) (hm : MeasurableSet R)
    (hR : R ⊆ S.Bad) {n : ℕ} {w : Fin n → α}
    (hinj : Function.Injective fun i => S.score (w i))
    (hbad : (S.withRemoved R hm hR).BadOut w) :
    S.BadOut w ∨ ∃ i, w i ∈ S.Removed \ R := by
  classical
  obtain ⟨i, hi, _, hib⟩ := ((S.withRemoved R hm hR).badOut_iff w).mp hbad
  by_cases hn : ∃ k, w k ∈ S.Removed \ R
  · exact .inr hn
  left
  have hiold : w i ∉ S.Removed := fun h => hn ⟨i, h, hi.1⟩
  obtain ⟨k, hk⟩ := S.exists_top (w := w) hiold
  let k₀ := Fin.find _ ⟨k, hk⟩
  have hk₀ : S.Top w k₀ := Fin.find_spec ⟨k, hk⟩
  refine (S.badOut_iff w).mpr ⟨k₀, hk₀, fun j hj => Fin.find_min ⟨k, hk⟩ hj, ?_⟩
  by_contra hb
  have hnotR : w k₀ ∉ R := fun h => hb (hR h)
  have he : k₀ = i := hinj (le_antisymm (hi.2 k₀ hnotR) (hk₀.2 i hiold))
  exact hb (show w k₀ ∈ S.Bad by rw [he]; exact hib)

private theorem next_share_filter_change (S : FilterSystem α) (R : Set α) (hm : MeasurableSet R)
    (hR : R ⊆ S.Bad) (j : ℕ) {d : ℝ} (hd : S.law.real (S.Removed \ R) ≤ d) :
    (S.withRemoved R hm hR).share (j + 1) ≤
      1 - (1 - S.share j) ^ 2 + (2 : ℝ) * (2 ^ j : ℕ) * d := by
  let n : ℕ := 2 ^ (j + 1)
  let B : Fin n → Set (Fin n → α) := fun i => (fun w => w i) ⁻¹' (S.Removed \ R)
  have ha :
      ∀ᵐ w ∂draws S.law n, (S.withRemoved R hm hR).BadOut w →
        w ∈ {w | S.BadOut w} ∪ ⋃ i, B i := by
    filter_upwards [S.ae_injective n] with w hw hb
    rcases bad_after_filter_change S R hm hR hw hb with h | ⟨i, hi⟩
    · exact .inl h
    · exact .inr (mem_iUnion.mpr ⟨i, hi⟩)
  have hmeasure : (S.withRemoved R hm hR).share (j + 1) ≤ S.share (j + 1) +
      (draws S.law n).real (⋃ i, B i) := by
    refine (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae ha)).trans (measureReal_union_le _ _)
  have hdraw (i : Fin n) : (draws S.law n).real (B i) ≤ d := by
    have h := (measurePreserving_eval (fun _ : Fin n => S.law) i).measureReal_preimage
      (S.measurableSet_removed.diff hm).nullMeasurableSet
    exact h.le.trans hd
  have hsum : (draws S.law n).real (⋃ i, B i) ≤ (2 : ℝ) * (2 ^ j : ℕ) * d := by
    refine (measureReal_iUnion_fintype_le B).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, d := sum_le_sum fun i _ => hdraw i
      _ = _ := by simp [n, pow_succ, mul_comm]
  linarith [S.sq_le_share_succ j]

/-- **One-step growth under changing filters.** Admitting at most `d j` newly unremoved bad
mass between levels `j` and `j + 1` increases bad share by at most `1 - (1 - q j) ^ 2 + 2 * 2 ^ j * d j`. -/
public theorem changing_filter_growth (S : FilterSystem α) (R : ℕ → Set α)
    (hm : ∀ j, MeasurableSet (R j)) (hR : ∀ j, R j ⊆ S.Bad)
    (d : ℕ → ℝ) (hd : ∀ j, S.law.real (R j \ R (j + 1)) ≤ d j) (j : ℕ) :
    (S.filterAt R hm hR (j + 1)).share (j + 1) ≤
      1 - (1 - (S.filterAt R hm hR j).share j) ^ 2 + 2 * (2 ^ j : ℕ) * d j :=
  next_share_filter_change (S.filterAt R hm hR j) (R (j + 1)) (hm (j + 1)) (hR (j + 1)) j (hd j)

private theorem changing_filter_squared_risk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : ℕ} {reject : ℕ → Fin c → Set Ω}
    {q d : ℕ → ℝ} {a η : ℝ} (hη : 0 ≤ η) (ha : a ≤ 1)
    (hm : ∀ j i, MeasurableSet (reject j i)) (hi : ∀ j, iIndepSet (reject j) μ)
    (hrate : ∀ j i, q j ≤ μ.real (reject j i)) (h0 : q 0 ≤ a)
    (hg : ∀ j, q (j + 1) ≤ 1 - (1 - q j) ^ 2 + 2 * (2 ^ j : ℕ) * d j)
    (hd : ∀ j, 2 * (2 ^ j : ℕ) * d j ≤ η) :
    (μ.real {ω | ∃ j, a < q j ∧ ω ∈ reaches reject j}) ^ 2 ≤ (1 - a + η) ^ c := by
  classical
  let E := {ω | ∃ j, a < q j ∧ ω ∈ reaches reject j}
  have hη' : 0 ≤ 1 - a + η := by linarith
  by_cases hex : ∃ j, a < q j
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun he => by
      have h := Nat.find_spec hex
      rw [he] at h
      exact h0.not_gt h
    have hstep : (1 - q j) ^ 2 < 1 - a + η := by
      have h := Nat.find_spec hex
      rw [hj] at h
      linarith [hg j, hd j]
    have hsub : E ⊆ ⋂ i, (reject j i)ᶜ := by
      rintro ω ⟨k, hk, hω⟩
      have h := Nat.find_min' hex hk
      exact mem_iInter.mpr fun i => hω j (by omega) i
    have hpass : μ (⋂ i, (reject j i)ᶜ) = ∏ i, μ (reject j i)ᶜ := by
      have hh : iIndep (fun i => MeasurableSpace.generateFrom {reject j i}) μ := hi j
      exact hh.meas_iInter fun i =>
        (MeasurableSpace.measurableSet_generateFrom (mem_singleton _)).compl
    have hcomp (i : Fin c) : μ.real ((reject j i)ᶜ) = 1 - μ.real (reject j i) :=
      probReal_compl_eq_one_sub (hm j i)
    have bound : μ.real E ≤ ∏ i, μ.real ((reject j i)ᶜ) := by
      refine (measureReal_mono hsub).trans_eq ?_
      rw [Measure.real, hpass, ENNReal.toReal_prod]
      rfl
    calc
      _ ≤ (∏ i, μ.real ((reject j i)ᶜ)) ^ 2 := pow_le_pow_left₀ measureReal_nonneg bound _
      _ = ∏ i, (μ.real ((reject j i)ᶜ)) ^ 2 := by rw [Finset.prod_pow]
      _ ≤ ∏ _i : Fin c, (1 - a + η) := by
        refine prod_le_prod (fun _ _ => sq_nonneg _) fun i _ => ?_
        exact (pow_le_pow_left₀ measureReal_nonneg (by rw [hcomp]; linarith [hrate j i]) _).trans
          hstep.le
      _ = _ := by simp
  · have he : E = ∅ := by
      ext ω
      exact ⟨fun ⟨j, hj, _⟩ => (hex ⟨j, hj⟩).elim, False.elim⟩
    change (μ.real E) ^ 2 ≤ _
    rw [he, measureReal_empty, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact pow_nonneg hη' _

private theorem sampling_reject_measurable {c : ℕ} (F : ℕ → Fin c → FilterSystem α)
    (j : ℕ) (k : Fin c) : MeasurableSet (rejects F j k) :=
  (measurable_pi_apply (X := fun p : ℕ × Fin c => Fin (2 ^ p.1) → α) (j, k))
    (F j k).measurableSet_badOut

private theorem sampling_reject_independent {c : ℕ} (S : FilterSystem α)
    (F : ℕ → Fin c → FilterSystem α) (j : ℕ) : iIndepSet (rejects F j) (S.checkLaw c) := by
  have hproj : iIndepFun (fun (i : ℕ × Fin c) (w : Checks α c) => w i) (S.checkLaw c) :=
    iIndepFun_infinitePi (P := fun i : ℕ × Fin c => draws S.law (2 ^ i.1))
      (X := fun _ w => w) (fun _ => measurable_id)
  have hj := hproj.precomp (g := fun k : Fin c => (j, k))
    (fun _ _ h => congrArg Prod.snd h)
  exact (iIndepSet_iff_meas_biInter (sampling_reject_measurable F j)).mpr
    (fun s => hj.measure_inter_preimage_eq_mul s (fun k _ => (F j k).measurableSet_badOut))

private theorem sampling_reject_rate {c : ℕ} (S : FilterSystem α)
    (F : ℕ → Fin c → FilterSystem α) (hLaw : ∀ j k, (F j k).law = S.law)
    (j : ℕ) (k : Fin c) : (S.checkLaw c).real (rejects F j k) = (F j k).share j := by
  have h := (measurePreserving_eval_infinitePi (fun i : ℕ × Fin c => draws S.law (2 ^ i.1))
    (j, k)).measureReal_preimage (F j k).measurableSet_badOut.nullMeasurableSet
  rw [share, hLaw j k]
  exact h

/-- **Reach-risk ceiling under changing filters.** If the initial level is safe (`≤ a`) and
newly admitted bad mass per doubling step satisfies `2 * 2 ^ j * d j ≤ η`, the squared
probability of ever reaching a level above `a` is at most `(1 - a + η) ^ c`. -/
public theorem changing_filter_sampling_risk (S : FilterSystem α) (R : ℕ → Set α)
    (hm : ∀ j, MeasurableSet (R j)) (hR : ∀ j, R j ⊆ S.Bad)
    (d : ℕ → ℝ) (hd : ∀ j, S.law.real (R j \ R (j + 1)) ≤ d j)
    (c : ℕ) {a η : ℝ} (hη : 0 ≤ η) (ha : a ≤ 1)
    (h0 : (S.filterAt R hm hR 0).share 0 ≤ a)
    (hbudget : ∀ j, 2 * (2 ^ j : ℕ) * d j ≤ η) :
    ((S.checkLaw c).real (riskEvent (fun j (_ : Fin c) => S.filterAt R hm hR j)
      (fun j => (S.filterAt R hm hR j).share j) a)) ^ 2 ≤ (1 - a + η) ^ c := by
  let F : ℕ → Fin c → FilterSystem α := fun j _ => S.filterAt R hm hR j
  exact changing_filter_squared_risk hη ha (sampling_reject_measurable F)
    (sampling_reject_independent S F)
    (fun j k => (sampling_reject_rate S F (fun _ _ => rfl) j k).ge)
    h0 (changing_filter_growth S R hm hR d hd) hbudget

/-- **Reach-risk ceiling for a fixed filter.** If level `0` is safe (`≤ a`), the probability of
ever reaching a level whose bad share is above `a` is at most `√(1 - a) ^ c`. Take
`S.withoutFilter` for a climb without a filter. -/
public theorem fixed_filter_sampling_risk (S : FilterSystem α) (c : ℕ) {a : ℝ}
    (h0 : S.share 0 ≤ a) :
    (S.checkLaw c).real (riskEvent (fun _ (_ : Fin c) => S) S.share a) ≤ √(1 - a) ^ c := by
  rcases le_or_gt a 1 with ha | ha
  · have h := changing_filter_sampling_risk S (fun _ => S.Removed)
      (fun _ => S.measurableSet_removed) (fun _ => S.removed_bad) (fun _ => 0) (by simp) c
      le_rfl ha h0 (by simp)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← pow_mul, mul_comm c 2, pow_mul, Real.sq_sqrt (by linarith)]
    rw [add_zero] at h
    exact h
  · have he : riskEvent (fun _ (_ : Fin c) => S) S.share a = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨K, hK, _⟩ => (hK.trans' ha).not_ge measureReal_le_one
    rw [he, measureReal_empty]
    positivity

end ChangingFilters

end AISafetyAtlas.Goodhart.FilteredPromotion

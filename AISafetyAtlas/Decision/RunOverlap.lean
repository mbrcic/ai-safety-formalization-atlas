module

public import AISafetyAtlas.Decision.MDP
public import AISafetyAtlas.Decision.ExpectENNReal
import Mathlib.Analysis.MeanInequalities

/-!
# How alike two runs stay

Two numbers say how alike two distributions are. `shared p q` is the mass that both give to the same outcomes, and
`overlap p q` is the Bhattacharyya coefficient. Both are `1` for equal distributions and `0` if no outcome is possible under
both. Both multiply along a run:

* `MDP.shared_run_ge`, `MDP.overlap_run_ge` -- if at every step the agents' choices are alike by at least `κ` and the
  worlds' responses by at least `l`, then the runs of `n` steps are alike by at least `(κ * l) ^ n`.
* `shared_mul_le_lexp_add`, `overlap_sq_mul_le_lexp_add` -- **who cannot tell must pay.** If every outcome costs at least `Δ`
  under one law or the other, the two average costs add up to at least `Δ * shared p q` and `Δ / 2 * overlap p q ^ 2`.

`sharedAll` is the shared mass of a whole family, with the same laws (`sharedAll_bind_ge`, `mul_sharedAll_le_sum_lexp`).

Which one to use: `shared` if the difference is rare and clear, `overlap` if it is common and slight.
Bounds that add up differences step by step say nothing after about `1 / δ` steps. These two do not run out.

The agents are compared after every history and the worlds at every state and action. If they differ for certain at one of
them, then `κ * l = 0` and nothing is said.

## Provenance

The method is the textbook two-point method for lower bounds in statistics. No novelty is claimed.
-/

namespace AISafetyAtlas.Decision

open scoped ENNReal

universe u v w

variable {X : Type u} {Y : Type v}

/-! ## The overlap of two distributions -/

/-- **How alike two distributions are**: `1` if they are the same, and less otherwise. -/
@[expose] public noncomputable def overlap (p q : PMF X) : ℝ≥0∞ := ∑' o, (p o * q o) ^ (1 / 2 : ℝ)

/-- The geometric mean of two probabilities as a real root. -/
public theorem rpow_half_mul_eq (p q : PMF X) (o : X) :
    (p o * q o) ^ (1 / 2 : ℝ) = ENNReal.ofReal √((p o).toReal * (q o).toReal) := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

private theorem sqrt_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a * b) ≤ (a + b) / 2 :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (a - b)]⟩

private theorem mean_eq (p q : PMF X) (o : X) :
    ENNReal.ofReal (((p o).toReal + (q o).toReal) / 2) = (p o + q o) / 2 := by
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ENNReal.ofReal_ofNat]

private theorem tsum_mean (p q : PMF X) : ∑' o, (p o + q o) / 2 = 1 := by
  simp only [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_add, p.tsum_coe, q.tsum_coe, one_add_one_eq_two,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

private theorem root_le (p q : PMF X) (o : X) : (p o * q o) ^ (1 / 2 : ℝ) ≤ (p o + q o) / 2 := by
  rw [rpow_half_mul_eq, ← mean_eq]
  exact ENNReal.ofReal_le_ofReal (sqrt_mul_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- No two are more alike than the same. -/
public theorem overlap_le_one (p q : PMF X) : overlap p q ≤ 1 :=
  (ENNReal.tsum_le_tsum (root_le p q)).trans_eq (tsum_mean p q)

/-- **Different distributions overlap less.** -/
public theorem overlap_lt_one {p q : PMF X} (h : p ≠ q) : overlap p q < 1 := by
  obtain ⟨o, ho⟩ : ∃ o, p o ≠ q o := by
    by_contra hc; push Not at hc; exact h (PMF.ext hc)
  rw [← tsum_mean p q]
  refine ENNReal.tsum_lt_tsum (i := o) (ne_top_of_le_ne_top ENNReal.one_ne_top (overlap_le_one p q)) (root_le p q) ?_
  have h1 : (p o).toReal ≠ (q o).toReal := fun h1 =>
    ho ((ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 h1)
  have h2 : 0 < ((p o).toReal - (q o).toReal) ^ 2 := by have := sub_ne_zero.2 h1; positivity
  have h3 : 0 ≤ (p o).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ (q o).toReal := ENNReal.toReal_nonneg
  have h5 : 0 < ((p o).toReal + (q o).toReal) / 2 := by
    rcases h3.eq_or_lt with h6 | h6
    · have : 0 < (q o).toReal := h4.lt_of_ne (h6 ▸ h1)
      linarith
    · linarith
  rw [rpow_half_mul_eq, ← mean_eq, ENNReal.ofReal_lt_ofReal_iff h5]
  exact (Real.sqrt_lt' h5).2 (by nlinarith)

private theorem root_mul_root (a b : ℝ≥0∞) : a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) = (a * b) ^ (1 / 2 : ℝ) :=
  (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)).symm

private theorem sq_root (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := by
  rw [← ENNReal.rpow_mul]; norm_num

/-- Cauchy-Schwarz for sums in `[0, ∞]`. -/
private theorem tsum_root_le (f g : X → ℝ≥0∞) : ∑' x, (f x * g x) ^ (1 / 2 : ℝ) ≤ ((∑' x, f x) * ∑' x, g x) ^ (1 / 2 : ℝ) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h := ENNReal.inner_le_Lp_mul_Lq s (fun x => f x ^ (1 / 2 : ℝ)) (fun x => g x ^ (1 / 2 : ℝ)) Real.HolderConjugate.two_two
  simp only [root_mul_root, sq_root] at h
  exact h.trans (ENNReal.rpow_le_rpow (mul_le_mul' (ENNReal.sum_le_tsum s) (ENNReal.sum_le_tsum s)) (by norm_num))

/-- **Mixtures of similar laws are similar.** -/
public theorem overlap_bind_ge (p q : PMF X) (f g : X → PMF Y) {κ : ℝ≥0∞} (h : ∀ x, κ ≤ overlap (f x) (g x)) :
    overlap p q * κ ≤ overlap (p.bind f) (q.bind g) := by
  calc overlap p q * κ = ∑' x, (p x * q x) ^ (1 / 2 : ℝ) * κ := by rw [overlap, ENNReal.tsum_mul_right]
    _ ≤ ∑' x, (p x * q x) ^ (1 / 2 : ℝ) * overlap (f x) (g x) := by gcongr with x; exact h x
    _ = ∑' y, ∑' x, ((p x * f x y) * (q x * g x y)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun x => ?_
        rw [overlap, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun y => by rw [root_mul_root, mul_mul_mul_comm]
    _ ≤ _ := ENNReal.tsum_le_tsum fun y => by
        rw [PMF.bind_apply, PMF.bind_apply]; exact tsum_root_le _ _

/-- A distribution overlaps itself fully. -/
@[simp]
public theorem overlap_self (p : PMF X) : overlap p p = 1 := by
  rw [overlap, ← p.tsum_coe]
  refine tsum_congr fun x => ?_
  rw [← root_mul_root, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num

/-- **Whoever sees less finds two laws more alike.** -/
public theorem overlap_map_ge (p q : PMF X) (f : X → Y) : overlap p q ≤ overlap (p.map f) (q.map f) :=
  (mul_one _).symm.le.trans (overlap_bind_ge p q _ _ fun _ => (overlap_self _).ge)

/-! ## The shared mass -/

/-- **The mass that two distributions share**: `1` if they are the same. -/
@[expose] public noncomputable def shared (p q : PMF X) : ℝ≥0∞ := ∑' x, min (p x) (q x)

/-- A distribution shares all of itself. -/
@[simp]
public theorem shared_self (p : PMF X) : shared p p = 1 := by simp [shared, p.tsum_coe]

/-- **Mixtures of laws that share mass share mass.** -/
public theorem shared_bind_ge (p q : PMF X) (f g : X → PMF Y) {κ : ℝ≥0∞} (h : ∀ x, κ ≤ shared (f x) (g x)) :
    shared p q * κ ≤ shared (p.bind f) (q.bind g) := by
  calc shared p q * κ = ∑' x, min (p x) (q x) * κ := by rw [shared, ENNReal.tsum_mul_right]
    _ ≤ ∑' x, min (p x) (q x) * shared (f x) (g x) := by gcongr with x; exact h x
    _ = ∑' y, ∑' x, min (p x) (q x) * min (f x y) (g x y) := by
        rw [ENNReal.tsum_comm]; exact tsum_congr fun x => ENNReal.tsum_mul_left.symm
    _ ≤ _ := ENNReal.tsum_le_tsum fun y => by
        rw [PMF.bind_apply, PMF.bind_apply]
        refine le_min (ENNReal.tsum_le_tsum fun x => ?_) (ENNReal.tsum_le_tsum fun x => ?_)
        · gcongr; exacts [min_le_left _ _, min_le_left _ _]
        · gcongr; exacts [min_le_right _ _, min_le_right _ _]

/-- **Whoever sees less finds that two laws share more.** -/
public theorem shared_map_ge (p q : PMF X) (f : X → Y) : shared p q ≤ shared (p.map f) (q.map f) :=
  (mul_one _).symm.le.trans (shared_bind_ge p q _ _ fun _ => (shared_self _).ge)

variable {S : Type u} {A : Type v} {O : Type w}

/-! ## Runs -/

/-- **The overlap multiplies along a run.** Two agents in two worlds, from the same start and with the same sensor. -/
public theorem MDP.overlap_run_ge (M N : MDP S A) (obs : S → O) (σ τ : Policy O A) (s : S) {κ l : ℝ≥0∞}
    (hσ : ∀ k, κ ≤ overlap (σ k) (τ k)) (hM : ∀ s a, l ≤ overlap (M.transition s a) (N.transition s a)) (n : ℕ) :
    (κ * l) ^ n ≤ overlap (M.run obs σ s n) (N.run obs τ s n) := by
  induction n with
  | zero => simp [MDP.run, overlap_self]
  | succ n ih =>
      rw [pow_succ]
      refine (mul_le_mul_left ih _).trans ?_
      refine overlap_bind_ge _ _ _ _ fun p => ?_
      refine (mul_le_mul_left (hσ p.2) l).trans (overlap_bind_ge _ _ _ _ fun a => ?_)
      refine (hM p.1 a).trans ((mul_one _).symm.le.trans (overlap_bind_ge _ _ _ _ fun s' => (overlap_self _).ge))

/-- **The shared mass multiplies along a run.** Two agents in two worlds, from the same start and with the same sensor. -/
public theorem MDP.shared_run_ge (M N : MDP S A) (obs : S → O) (σ τ : Policy O A) (s : S) {κ l : ℝ≥0∞}
    (hσ : ∀ k, κ ≤ shared (σ k) (τ k)) (hM : ∀ s a, l ≤ shared (M.transition s a) (N.transition s a)) (n : ℕ) :
    (κ * l) ^ n ≤ shared (M.run obs σ s n) (N.run obs τ s n) := by
  induction n with
  | zero => simp [MDP.run]
  | succ n ih =>
      rw [pow_succ]
      refine (mul_le_mul_left ih _).trans ?_
      refine shared_bind_ge _ _ _ _ fun p => ?_
      refine (mul_le_mul_left (hσ p.2) l).trans (shared_bind_ge _ _ _ _ fun a => ?_)
      exact (hM p.1 a).trans ((mul_one _).symm.le.trans (shared_bind_ge _ _ _ _ fun s' => (shared_self _).ge))

/-! ## Who cannot tell must pay -/

/-- **Who cannot tell must pay**: two laws, and what an outcome costs under each. -/
public theorem shared_mul_le_lexp_add (p q : PMF X) {f g : X → ℝ≥0∞} {Δ : ℝ≥0∞} (h : ∀ x, Δ ≤ f x + g x) :
    Δ * shared p q ≤ lexp p f + lexp q g := by
  rw [lexp, lexp, ← ENNReal.tsum_add, shared, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  calc _ = min (p x) (q x) * Δ := mul_comm _ _
    _ ≤ min (p x) (q x) * (f x + g x) := by gcongr; exact h x
    _ = min (p x) (q x) * f x + min (p x) (q x) * g x := mul_add _ _ _
    _ ≤ _ := by gcongr; exacts [min_le_left _ _, min_le_right _ _]

/-- The square of the overlap is at most twice the shared mass. -/
public theorem overlap_sq_le (p q : PMF X) : overlap p q ^ 2 ≤ 2 * shared p q := by
  have h2 : overlap p q ≤ (shared p q * ∑' x, max (p x) (q x)) ^ (1 / 2 : ℝ) := by
    refine le_trans (le_of_eq (tsum_congr fun x => ?_)) (tsum_root_le _ _)
    rw [min_mul_max]
  have h3 : ∑' x, max (p x) (q x) ≤ 2 := by
    refine (ENNReal.tsum_le_tsum fun x => max_le_add_of_nonneg zero_le zero_le).trans_eq ?_
    rw [ENNReal.tsum_add, p.tsum_coe, q.tsum_coe, one_add_one_eq_two]
  calc overlap p q ^ 2 ≤ ((shared p q * ∑' x, max (p x) (q x)) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = shared p q * ∑' x, max (p x) (q x) := by rw [← ENNReal.rpow_natCast]; exact sq_root _
    _ ≤ _ := by rw [mul_comm]; gcongr

/-- The same with the overlap. For one pair of laws it is the weaker of the two (`overlap_sq_le`). It helps along a run, where
it is `MDP.overlap_run_ge` that gives more if the difference is slight at every step. -/
public theorem overlap_sq_mul_le_lexp_add (p q : PMF X) {f g : X → ℝ≥0∞} {Δ : ℝ≥0∞} (h : ∀ x, Δ ≤ f x + g x) :
    Δ * overlap p q ^ 2 ≤ 2 * (lexp p f + lexp q g) :=
  calc Δ * overlap p q ^ 2 ≤ Δ * (2 * shared p q) := by gcongr; exact overlap_sq_le p q
    _ = 2 * (Δ * shared p q) := by ring
    _ ≤ _ := by gcongr; exact shared_mul_le_lexp_add p q h

/-! ## The mass that many distributions share -/

variable {ι : Type*}

/-- **The mass that a whole family of distributions shares.** For two it is `shared` (`sharedAll_pair`). -/
@[expose] public noncomputable def sharedAll (p : ι → PMF X) : ℝ≥0∞ := ∑' x, ⨅ i, p i x

/-- For a pair this is the shared mass. -/
public theorem sharedAll_pair (p q : PMF X) : sharedAll (fun b : Bool => cond b p q) = shared p q :=
  tsum_congr fun x => by rw [iInf_bool_eq]; rfl

/-- Equal distributions share everything. -/
@[simp]
public theorem sharedAll_const [Nonempty ι] (p : PMF X) : sharedAll (fun _ : ι => p) = 1 := by simp [sharedAll, p.tsum_coe]

/-- **Mixtures of families that share mass share mass.** Only what all laws of the family can show matters. -/
public theorem sharedAll_bind_ge_of_support (p : ι → PMF X) (f : ι → X → PMF Y) {κ : ℝ≥0∞}
    (h : ∀ x, (∀ i, p i x ≠ 0) → κ ≤ sharedAll fun i => f i x) : sharedAll p * κ ≤ sharedAll fun i => (p i).bind (f i) := by
  calc sharedAll p * κ = ∑' x, (⨅ i, p i x) * κ := by rw [sharedAll, ENNReal.tsum_mul_right]
    _ ≤ ∑' x, (⨅ i, p i x) * sharedAll fun i => f i x := ENNReal.tsum_le_tsum fun x => by
        by_cases hx : ∀ i, p i x ≠ 0
        · gcongr; exact h x hx
        · push Not at hx
          obtain ⟨i, hi⟩ := hx
          have : (⨅ i, p i x) = 0 := le_antisymm ((iInf_le _ i).trans hi.le) zero_le
          simp [this]
    _ = ∑' y, ∑' x, (⨅ i, p i x) * ⨅ i, f i x y := by
        rw [ENNReal.tsum_comm]; exact tsum_congr fun x => ENNReal.tsum_mul_left.symm
    _ ≤ _ := ENNReal.tsum_le_tsum fun y => le_iInf fun i => by
        rw [PMF.bind_apply]
        refine ENNReal.tsum_le_tsum fun x => ?_
        gcongr <;> exact iInf_le _ i

/-- The same with one bound for everything that can be seen. -/
public theorem sharedAll_bind_ge (p : ι → PMF X) (f : ι → X → PMF Y) {κ : ℝ≥0∞}
    (h : ∀ x, κ ≤ sharedAll fun i => f i x) : sharedAll p * κ ≤ sharedAll fun i => (p i).bind (f i) :=
  sharedAll_bind_ge_of_support p f fun x _ => h x

/-- **Who cannot tell must pay**, for a whole family: if every outcome costs `Δ` or more over all laws together, the average
costs add up to at least `Δ` times the mass that all share. -/
public theorem mul_sharedAll_le_sum_lexp [Fintype ι] (p : ι → PMF X) {f : ι → X → ℝ≥0∞} {Δ : ℝ≥0∞}
    (h : ∀ x, Δ ≤ ∑ i, f i x) : Δ * sharedAll p ≤ ∑ i, lexp (p i) (f i) := by
  simp only [lexp]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, sharedAll, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  calc Δ * ⨅ i, p i x ≤ (∑ i, f i x) * ⨅ i, p i x := by gcongr; exact h x
    _ = ∑ i, (⨅ j, p j x) * f i x := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by gcongr; exact iInf_le _ i

end AISafetyAtlas.Decision

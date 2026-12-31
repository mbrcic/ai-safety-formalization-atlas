module

public import AISafetyAtlas.Learning.ScalingLimits
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How the free energy turns into a power law

The free energy of `N` examples is `-log` of the chance that a Bayesian learner gives them. It is the total loss of this learner, and its slope in `N` is the loss on the next example. For a fixed model S. Watanabe proves that it
grows like `lam * log N`, so the loss falls like `lam / N`. Large language models show slower power laws. Here the step between the two is proved, for a model with many independent parts that are used at different frequencies.

**Facts.** The parts are random facts.

* `neg_log_evidence`, `mean_neg_log_evidence` -- the free energy is the size of the facts that the examples show, and `factEnergy` is its mean.
* `factEnergy_succ`, `factEnergy_le_total` -- its slope is the bound of `ScalingLimits.data_le`, and no way of learning has a smaller total loss.
* `factEnergy_le`, `le_factEnergy` -- **`N` examples act like a price of `1 / N`.** Up to the factor `1 - 1 / e`, the free energy is `∑ i, min (N * f i) 1 * log |V i|`. This is `N` times the sum in `memory_price_le` at the price `1 / N`.
* `factEnergy_sub_le` -- so a model with a memory of `k` nats loses at least `(factEnergy V f N - k) / N`, for every `N`. Memory and data are limited by the same function of the frequencies.
* `factEnergy_power_le`, `le_factEnergy_power` -- if use falls like `i ^ (-α)`, the free energy is of the order `N ^ (1 / α)`.

**Parameters.** Each part has its own parameters with a prior `φ` and a mean loss `H`. The prior gives a loss of at most `ε` at least the volume `C * ε ^ lam`; the best `lam` is the learning coefficient.

* `freeEnergy_le_log`, `freeEnergy_le_mul`, `freeEnergy_mono`, `freeEnergy_pos` -- one part: at most `lam * log x` and a constant.
* `freeEnergy_parts` -- independent parts add up, and part `i` counts as if it had seen `N * f i` examples.
* `freeEnergy_power_le`, `le_freeEnergy_power` -- **with a power law of use, `lam * log N` turns into `N ^ (1 / α)`,** for any number of parts. The number of parts in use grows with the data; `lam` only changes the factor.
* `freeEnergy_le_log_of_parts` -- when the data has reached all `K` parts, the bound is `K * lam * log N` again. So the power law ends at about `N = K ^ α / c`.

## Scope

* The parts are independent and their frequencies are known to the learner. If the frequencies have to be learned, there are further terms, see the paper by Boucheron and others below.
* `freeEnergy` uses the mean loss `H`, not the loss on random examples. By Jensen's inequality the expected free energy of random examples is at most this. The upper bounds carry over; for the lower bound with parameters this is not shown.
* These are statements about Bayesian learning and, for facts, about the best way of learning. That gradient descent does as well is not claimed.

## Provenance

W. Bialek, I. Nemenman and N. Tishby, *Predictability, complexity and learning* (Neural Computation 13, 2001; arXiv:physics/0007070), derive with methods of physics that this quantity grows like `(K / 2) * log N` for `K` parameters and like a power of `N`
for infinitely many, and they say that the power law comes from a number of parameters that grows with the data. S. Boucheron, A. Garivier and E. Gassiat, *Coding on countably infinite alphabets* (IEEE Trans. Inf. Theory 55, 2009; arXiv:0801.2456),
Theorem 6, prove the order `N ^ (1 / α)`, up to a power of `log N`, for the redundancy of codes for symbols under a power-law envelope. The count of facts seen is an occupancy problem, see A. Gnedin, B. Hansen and J. Pitman (Probability Surveys 4, 2007).
The bound by the volume of the prior is the standard first step of S. Watanabe's theory.
-/

namespace AISafetyAtlas.Learning.FreeEnergyScaling

open Finset MeasureTheory WeightCapacity ScalingLimits

/-! ### The free energy of a table of facts -/

section Facts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-- The chance, under equally likely tables, of the answers that the examples `s` show for the table `x`. -/
@[expose] public noncomputable def evidence [∀ i, DecidableEq (V i)] {N : ℕ} (s : Fin N → ι) (x : ∀ i, V i) : ℝ :=
  #{y : ∀ i, V i | ∀ j, y (s j) = x (s j)} / Fintype.card (∀ i, V i)

/-- **The free energy of the examples is the size of the facts that they show.** -/
public theorem neg_log_evidence [∀ i, DecidableEq (V i)] {N : ℕ} (s : Fin N → ι) (x : ∀ i, V i) :
    -Real.log (evidence s x) = ∑ i, if ∀ j, s j ≠ i then 0 else Real.log (Fintype.card (V i)) := by
  have hV : ∀ i, (Fintype.card (V i) : ℝ) ≠ 0 := fun i => by exact_mod_cast Fintype.card_ne_zero
  have e : (univ.filter fun y : ∀ i, V i => ∀ j, y (s j) = x (s j)) = Fintype.piFinset fun i => if ∀ j, s j ≠ i then univ else {x i} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      split_ifs with k
      · exact mem_univ _
      · push Not at k
        obtain ⟨j, rfl⟩ := k
        exact mem_singleton.2 (h j)
    · intro h j
      have := h (s j)
      rwa [if_neg (fun k => k j rfl), mem_singleton] at this
  rw [evidence, e, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib, Real.log_prod, ← sum_neg_distrib]
  · refine sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [card_univ, div_self (hV i), Real.log_one, neg_zero]
    · rw [card_singleton, Nat.cast_one, one_div, Real.log_inv, neg_neg]
  · intro i _
    split_ifs
    · rw [card_univ, div_self (hV i)]; exact one_ne_zero
    · rw [card_singleton]; exact div_ne_zero (by simp) (hV i)

/-- The expected free energy of `N` examples drawn with the frequencies `f`. -/
@[expose] public noncomputable def factEnergy (V : ι → Type*) [∀ i, Fintype (V i)] (f : ι → ℝ) (N : ℕ) : ℝ :=
  ∑ i, (1 - (1 - f i) ^ N) * Real.log (Fintype.card (V i))

/-- `factEnergy` is the mean of `-log evidence`, for every table. -/
public theorem mean_neg_log_evidence [∀ i, DecidableEq (V i)] {f : ι → ℝ} (hf1 : ∑ i, f i = 1) {N : ℕ} (x : ∀ i, V i) :
    ∑ s : Fin N → ι, (∏ j, f (s j)) * -Real.log (evidence s x) = factEnergy V f N := by
  have all : ∑ s : Fin N → ι, ∏ j, f (s j) = 1 := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum]; simp [hf1]
  simp only [neg_log_evidence, mul_sum, factEnergy]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [chance_unseen hf1, ← all, ← sum_sub_distrib, sum_mul]
  exact sum_congr rfl fun s _ => by split_ifs <;> simp

omit [DecidableEq ι] [∀ i, Nonempty (V i)] in
/-- **The loss is the slope of the free energy.** One more example adds the bound of `data_le`. -/
public theorem factEnergy_succ (f : ι → ℝ) (N : ℕ) :
    factEnergy V f (N + 1) - factEnergy V f N = ∑ i, f i * (1 - f i) ^ N * Real.log (Fintype.card (V i)) := by
  rw [factEnergy, factEnergy, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] [∀ i, Nonempty (V i)] in
private theorem factEnergy_zero (f : ι → ℝ) : factEnergy V f 0 = 0 := by simp [factEnergy]

/-- **No way of learning beats the free energy.** Over the examples `0, ..., N - 1`, each asked before it is shown, every learner loses at least `factEnergy V f N` in all. -/
public theorem factEnergy_le_total {Θ : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hf1 : ∑ i, f i = 1) (N : ℕ) (q : Θ → ∀ i, V i → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v)
    (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : ∀ n, (Fin n → ι) → (∀ i, V i) → Θ) (pos : ∀ n s x i, 0 < q (train n s x) i (x i))
    (seen : ∀ n s x i v, (∀ j, s j ≠ i) → train n s (Function.update x i v) = train n s x) :
    factEnergy V f N ≤ ∑ n ∈ range N, ∑ s : Fin n → ι, (∏ j, f (s j)) * ∑ i, f i * loss q (train n s) i := by
  have := sum_le_sum fun n (_ : n ∈ range N) => (factEnergy_succ (V := V) f n).le.trans (data_le hf hf1 q h0 h1 (train n) (pos n) (seen n))
  rwa [sum_range_sub, factEnergy_zero, sub_zero] at this

/-! ### Free energy and the price of memory -/

omit [DecidableEq ι] in
/-- **`N` examples act like a price of `1 / N`,** upper half: the free energy is at most `N` times the value at the price `1 / N` in `memory_price_le`. -/
public theorem factEnergy_le {f : ι → ℝ} (hf1 : ∀ i, f i ≤ 1) (N : ℕ) :
    factEnergy V f N ≤ ∑ i, min (N * f i) 1 * Real.log (Fintype.card (V i)) := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_min ?_ ?_) (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))
  · have := one_add_mul_le_pow (a := -f i) (by linarith [hf1 i]) N
    rw [← sub_eq_add_neg] at this
    linarith
  · have := pow_nonneg (sub_nonneg.2 (hf1 i)) N
    linarith

private theorem cap_le {u : ℝ} (hu : 0 ≤ u) : (1 - Real.exp (-1)) * min u 1 ≤ 1 - Real.exp (-u) := by
  rcases le_total u 1 with h | h
  · have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-1)) (sub_nonneg.2 h) hu (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at this
    rw [min_eq_left h]; linarith
  · rw [min_eq_right h, mul_one]
    linarith [Real.exp_le_exp.2 (neg_le_neg h)]

omit [DecidableEq ι] in
/-- **`N` examples act like a price of `1 / N`,** lower half: the two agree up to the factor `1 - 1 / e`. -/
public theorem le_factEnergy {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) (N : ℕ) :
    (1 - Real.exp (-1)) * ∑ i, min (N * f i) 1 * Real.log (Fintype.card (V i)) ≤ factEnergy V f N := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((cap_le (mul_nonneg N.cast_nonneg (hf i))).trans ?_) (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))
  have : (1 - f i) ^ N ≤ Real.exp (-(N * f i)) := by
    rw [← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.2 (hf1 i)) (by linarith [Real.add_one_le_exp (-f i)]) N
  linarith

/-- **Free energy bounds what a small model can do.** A model with `|W|` states loses at least `(factEnergy V f N - log |W|) / N`, for every `N`.
So a model that holds less than the free energy of `N` examples cannot reach a small loss, with any amount of data. -/
public theorem factEnergy_sub_le {W : Type*} [Fintype W] [Nonempty W] (q : W → ∀ i, V i → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1)
    (train : (∀ i, V i) → W) (pos : ∀ x i, 0 < q (train x) i (x i)) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) {N : ℕ} (hN : 0 < N) :
    (factEnergy V f N - Real.log (Fintype.card W)) / N ≤ ∑ i, f i * loss q train i := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have p := memory_price_le q h0 h1 train pos f hf (inv_pos.2 n0).le
  have e : ∑ i, min (N * f i) 1 * Real.log (Fintype.card (V i)) = N * ∑ i, min (f i) (N : ℝ)⁻¹ * Real.log (Fintype.card (V i)) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc, mul_min_of_nonneg _ _ n0.le, mul_inv_cancel₀ n0.ne']
  rw [div_le_iff₀ n0]
  have u := factEnergy_le (V := V) hf1 N
  rw [e] at u
  have := mul_le_mul_of_nonneg_left p n0.le
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ n0.ne', one_mul] at this
  linarith

end Facts

/-! ### Power laws -/

/-- The places after `y` add at most `1 + y / (α - 1)`. -/
private theorem tail_sum_le {α y : ℝ} (hα : 1 < α) (hy : 0 < y) (K : ℕ) :
    ∑ i : Fin K with y < (i.val : ℝ) + 1, (y / ((i.val : ℝ) + 1)) ^ α ≤ 1 + y / (α - 1) := by
  have a0 : 0 < α - 1 := by linarith
  set m := ⌊y⌋₊ + 1 with hm
  have ym : y < m := by simpa [hm] using Nat.lt_floor_add_one y
  have m0 : (0 : ℝ) < m := by positivity
  have e : ∑ i : Fin K with y < (i.val : ℝ) + 1, (y / ((i.val : ℝ) + 1)) ^ α = ∑ n ∈ Ico m (K + 1), (y / (n : ℝ)) ^ α := by
    rw [sum_filter, Fin.sum_univ_eq_sum_range (fun n => if y < (n : ℝ) + 1 then (y / ((n : ℝ) + 1)) ^ α else 0) K, ← sum_filter]
    refine sum_bij (fun n _ => n + 1) (fun n hn => ?_) (fun _ _ _ _ h => by omega) (fun n hn => ?_) fun n _ => by push_cast; rfl
    · rw [mem_filter, mem_range] at hn
      have : ⌊y⌋₊ < n + 1 := (Nat.floor_lt hy.le).2 (by exact_mod_cast hn.2)
      rw [mem_Ico]; omega
    · rw [mem_Ico] at hn
      refine ⟨n - 1, ?_, by omega⟩
      have h1 : 1 ≤ n := by omega
      rw [mem_filter, mem_range, Nat.cast_sub h1, Nat.cast_one, sub_add_cancel]
      exact ⟨by omega, lt_of_lt_of_le ym (by exact_mod_cast hn.1)⟩
  rw [e]
  by_cases h : m < K + 1
  · rw [sum_eq_sum_Ico_succ_bot h]
    refine add_le_add (Real.rpow_le_one (by positivity) ((div_le_one m0).2 ym.le) (by linarith)) ?_
    have hmK : m ≤ K := by omega
    have i := AntitoneOn.sum_le_integral_Ico (f := fun x : ℝ => x ^ (-α)) hmK fun x hx z _ hxz =>
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le m0 hx.1) hxz (by linarith)
    rw [integral_rpow (Or.inr ⟨by linarith, fun h => by
      rw [Set.uIcc_of_le (by exact_mod_cast hmK)] at h
      exact absurd h.1 (not_le.2 m0)⟩)] at i
    have s : ∑ n ∈ Ico (m + 1) (K + 1), (y / (n : ℝ)) ^ α = y ^ α * ∑ n ∈ Ico m K, ((n + 1 : ℕ) : ℝ) ^ (-α) := by
      rw [mul_sum, ← sum_Ico_add' (fun n : ℕ => (y / (n : ℝ)) ^ α) m K 1]
      refine sum_congr rfl fun n _ => ?_
      rw [Real.div_rpow hy.le (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]
    rw [s]
    have K0 : (0 : ℝ) ≤ (K : ℝ) ^ (-α + 1) := by positivity
    have mono : (m : ℝ) ^ (-α + 1) ≤ y ^ (-α + 1) := Real.rpow_le_rpow_of_nonpos hy ym.le (by linarith)
    have i' : ∑ n ∈ Ico m K, ((n + 1 : ℕ) : ℝ) ^ (-α) ≤ y ^ (-α + 1) / (α - 1) := by
      refine i.trans ?_
      rw [show -α + 1 = -(α - 1) by ring, div_neg, ← neg_div, neg_sub]
      rw [show -α + 1 = -(α - 1) by ring] at K0 mono
      exact div_le_div_of_nonneg_right (by linarith) a0.le
    refine (mul_le_mul_of_nonneg_left i' (by positivity)).trans (le_of_eq ?_)
    rw [← mul_div_assoc, ← Real.rpow_add hy]; simp
  · rw [Ico_eq_empty (by omega), sum_empty]; positivity

/-- The places up to `y` are `min K ⌊y⌋` many. -/
private theorem card_head {y : ℝ} (hy : 0 ≤ y) (K : ℕ) : #{i : Fin K | (i.val : ℝ) + 1 ≤ y} = min K ⌊y⌋₊ := by
  have : (univ.filter fun i : Fin K => (i.val : ℝ) + 1 ≤ y) = univ.filter fun i : Fin K => i.val < ⌊y⌋₊ := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rw [← Nat.succ_le_iff, Nat.le_floor_iff hy]; push_cast; rfl
  rw [this, Fin.card_filter_val_lt]

private theorem mul_power {c α N : ℝ} (hc : 0 ≤ c) (hα : 1 < α) (hN : 0 ≤ N) (i : ℕ) :
    N * (c * ((i : ℝ) + 1) ^ (-α)) = ((c * N) ^ α⁻¹ / ((i : ℝ) + 1)) ^ α := by
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith), Real.rpow_one, Real.rpow_neg (by positivity)]
  ring

section PowerFacts

variable {K : ℕ} {V : Fin K → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-- **The free energy of facts used by a power law is a power of the data,** upper half: at most of the order `N ^ (1 / α)`, for any number of facts. -/
public theorem factEnergy_power_le {c α L : ℝ} (hc : 0 < c) (hα : 1 < α) (hL : 0 ≤ L) (size : ∀ i, Real.log (Fintype.card (V i)) = L)
    (hf1 : ∀ i : Fin K, c * ((i.val : ℝ) + 1) ^ (-α) ≤ 1) {N : ℕ} (hN : 0 < N) :
    factEnergy V (fun i : Fin K => c * ((i.val : ℝ) + 1) ^ (-α)) N ≤ (1 + α / (α - 1) * (c * N) ^ α⁻¹) * L := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have a0 : 0 < α - 1 := by linarith
  set y := (c * N) ^ α⁻¹
  have y0 : 0 < y := Real.rpow_pos_of_pos (mul_pos hc n0) _
  refine (factEnergy_le hf1 N).trans ?_
  simp only [size, ← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hL
  rw [← sum_filter_add_sum_filter_not univ fun i : Fin K => y < (i.val : ℝ) + 1]
  have A : ∑ i : Fin K with y < (i.val : ℝ) + 1, min (N * (c * ((i.val : ℝ) + 1) ^ (-α))) 1 ≤ 1 + y / (α - 1) :=
    (sum_le_sum fun i _ => (min_le_left _ _).trans (mul_power hc.le hα n0.le i.val).le).trans (tail_sum_le hα y0 K)
  have B : ∑ i : Fin K with ¬ y < (i.val : ℝ) + 1, min (N * (c * ((i.val : ℝ) + 1) ^ (-α))) 1 ≤ y := by
    refine (sum_le_sum fun i _ => min_le_right _ _).trans ?_
    simp only [not_lt, sum_const, nsmul_eq_mul, mul_one, card_head y0.le]
    exact le_trans (by exact_mod_cast min_le_right _ _) (Nat.floor_le y0.le)
  have e : 1 + α / (α - 1) * y = 1 + y / (α - 1) + y := by field_simp; ring
  rw [e]; exact add_le_add A B

/-- **The free energy of facts used by a power law is a power of the data,** lower half: at least `(1 - 1 / e) * L` for each of the first `(c * N) ^ (1 / α)` facts. -/
public theorem le_factEnergy_power {c α L : ℝ} (hc : 0 < c) (hα : 1 < α) (hL : 0 ≤ L) (size : ∀ i, Real.log (Fintype.card (V i)) = L)
    (hf1 : ∀ i : Fin K, c * ((i.val : ℝ) + 1) ^ (-α) ≤ 1) (N : ℕ) :
    (1 - Real.exp (-1)) * (min K ⌊(c * N) ^ α⁻¹⌋₊ : ℕ) * L ≤ factEnergy V (fun i : Fin K => c * ((i.val : ℝ) + 1) ^ (-α)) N := by
  have e1 : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by norm_num))
  refine le_trans ?_ (le_factEnergy (fun i => by positivity) hf1 N)
  simp only [size, ← sum_mul]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hL) e1
  have y0 : 0 ≤ (c * (N : ℝ)) ^ α⁻¹ := by positivity
  rw [← card_head y0 K, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · rw [mul_power hc.le hα N.cast_nonneg, min_eq_right (Real.one_le_rpow ((one_le_div (by positivity)).2 h) (by linarith))]; simp
  · positivity

end PowerFacts

/-! ### Free energy with parameters -/

section Parameters

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The free energy of a prior `φ` and a mean loss `H` at the weight `x` of the data: `-log ∫ exp (-x * H) dφ`. -/
@[expose] public noncomputable def freeEnergy (φ : Measure Ω) (H : Ω → ℝ) (x : ℝ) : ℝ := -Real.log (∫ w, Real.exp (-x * H w) ∂φ)

variable (φ : Measure Ω) [IsProbabilityMeasure φ] {H : Ω → ℝ}

private theorem integrable_exp (hm : Measurable H) (h0 : ∀ w, 0 ≤ H w) {x : ℝ} (hx : 0 ≤ x) : Integrable (fun w => Real.exp (-x * H w)) φ :=
  Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs, Real.abs_exp]; exact Real.exp_le_one_iff.2 (by nlinarith [h0 w]))

private theorem integral_exp_pos (hm : Measurable H) (h0 : ∀ w, 0 ≤ H w) {x : ℝ} (hx : 0 ≤ x) : 0 < ∫ w, Real.exp (-x * H w) ∂φ :=
  _root_.MeasureTheory.integral_exp_pos (integrable_exp φ hm h0 hx)

/-- With little data the free energy is at most in proportion to the data. -/
public theorem freeEnergy_le_mul (hm : Measurable H) (h0 : ∀ w, 0 ≤ H w) {B : ℝ} (hB : ∀ w, H w ≤ B) {x : ℝ} (hx : 0 ≤ x) : freeEnergy φ H x ≤ x * B := by
  have : Real.exp (-(x * B)) ≤ ∫ w, Real.exp (-x * H w) ∂φ := by
    calc _ = ∫ _w, Real.exp (-(x * B)) ∂φ := by simp
      _ ≤ _ := integral_mono (integrable_const _) (integrable_exp φ hm h0 hx) fun w => Real.exp_le_exp.2 (by nlinarith [hB w])
  have := Real.log_le_log (Real.exp_pos _) this
  rw [Real.log_exp] at this
  rw [freeEnergy]; linarith

/-- **With much data it is at most `lam * log x` and a constant,** if the prior gives the parameters with a loss of at most `ε` at least the volume `C * ε ^ lam`. -/
public theorem freeEnergy_le_log (hm : Measurable H) (h0 : ∀ w, 0 ≤ H w) {C lam : ℝ} (hC : 0 < C)
    (vol : ∀ ε, 0 < ε → ε ≤ 1 → C * ε ^ lam ≤ φ.real {w | H w ≤ ε}) {x : ℝ} (hx : 1 ≤ x) : freeEnergy φ H x ≤ 1 - Real.log C + lam * Real.log x := by
  have x0 : 0 < x := by linarith
  have m := mul_meas_ge_le_integral_of_nonneg (μ := φ) (f := fun w => Real.exp (-x * H w)) (Filter.Eventually.of_forall fun w => (Real.exp_pos _).le)
    (integrable_exp φ hm h0 x0.le) (Real.exp (-1))
  have s : {w | H w ≤ x⁻¹} = {w | Real.exp (-1) ≤ Real.exp (-x * H w)} := by
    ext w
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
    rw [← one_div, le_div_iff₀ x0]
    constructor <;> intro h <;> linarith
  rw [← s] at m
  have v := vol x⁻¹ (inv_pos.2 x0) (inv_le_one_of_one_le₀ hx)
  have k := (mul_le_mul_of_nonneg_left v (Real.exp_pos (-1)).le).trans m
  have l := Real.log_le_log (by positivity) k
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_mul hC.ne' (by positivity), Real.log_rpow (by positivity), Real.log_inv] at l
  rw [freeEnergy]; linarith

/-- More data, more free energy. -/
public theorem freeEnergy_mono (hm : Measurable H) (h0 : ∀ w, 0 ≤ H w) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : freeEnergy φ H x ≤ freeEnergy φ H y :=
  neg_le_neg <| Real.log_le_log (integral_exp_pos φ hm h0 (hx.trans h)) <|
    integral_mono (integrable_exp φ hm h0 (hx.trans h)) (integrable_exp φ hm h0 hx) fun w => Real.exp_le_exp.2 (by nlinarith [h0 w])

private theorem freeEnergy_nonneg (hm : Measurable H) (h0 : ∀ w, 0 ≤ H w) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ freeEnergy φ H x := by
  have := freeEnergy_mono φ hm h0 le_rfl hx
  simpa [freeEnergy] using this

/-- The free energy is positive as soon as the prior gives some weight to parameters with a loss. -/
public theorem freeEnergy_pos (hm : Measurable H) (h0 : ∀ w, 0 ≤ H w) (some : 0 < φ {w | 0 < H w}) {x : ℝ} (hx : 0 < x) : 0 < freeEnergy φ H x := by
  have i := integrable_exp φ hm h0 hx.le
  have p : 0 < ∫ w, (1 - Real.exp (-x * H w)) ∂φ := by
    rw [integral_pos_iff_support_of_nonneg (fun w => sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [h0 w]))) ((integrable_const 1).sub i)]
    refine some.trans_le (measure_mono fun w hw => ?_)
    have : Real.exp (-x * H w) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by have := mul_pos hx (show 0 < H w from hw); linarith)
    exact (sub_pos.2 this).ne'
  rw [integral_sub (integrable_const 1) i] at p
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at p
  exact neg_pos.2 (Real.log_neg (integral_exp_pos φ hm h0 hx.le) (by linarith))

/-- **Independent parts add up.** If the mean loss is `∑ i, f i * H (w i)`, with one block of parameters for each part, part `i` counts as if it alone had seen `N * f i` examples. -/
public theorem freeEnergy_parts {K : ℕ} (hm : Measurable H) (h0 : ∀ w, 0 ≤ H w) {f : Fin K → ℝ} (hf : ∀ i, 0 ≤ f i) {N : ℝ} (hN : 0 ≤ N) :
    freeEnergy (Measure.pi fun _ : Fin K => φ) (fun w => ∑ i, f i * H (w i)) N = ∑ i, freeEnergy φ H (N * f i) := by
  have e : ∀ w : Fin K → Ω, Real.exp (-N * ∑ i, f i * H (w i)) = ∏ i, Real.exp (-(N * f i) * H (w i)) := fun w => by
    rw [← Real.exp_sum, mul_sum]; congr 1; exact sum_congr rfl fun i _ => by ring
  simp only [freeEnergy, e]
  rw [integral_fintype_prod_eq_prod (fun i w => Real.exp (-(N * f i) * H w)), Real.log_prod fun i _ => (integral_exp_pos φ hm h0 (mul_nonneg hN (hf i))).ne', sum_neg_distrib]

/-- **`lam * log N` becomes a power of `N`,** upper half. Each of `K` parts has the learning coefficient `lam`, and part `i` is used `c * i ^ (-α)`.
Then the free energy of all parts is at most of the order `(c * N) ^ (1 / α)`, for any `K`. -/
public theorem freeEnergy_power_le {K : ℕ} (hm : Measurable H) (h0 : ∀ w, 0 ≤ H w) {B C lam : ℝ} (hB : ∀ w, H w ≤ B) (hC : 0 < C) (hC1 : C ≤ 1) (hlam : 0 ≤ lam)
    (vol : ∀ ε, 0 < ε → ε ≤ 1 → C * ε ^ lam ≤ φ.real {w | H w ≤ ε}) {c α N : ℝ} (hc : 0 < c) (hα : 1 < α) (hN : 0 < N) :
    freeEnergy (Measure.pi fun _ : Fin K => φ) (fun w => ∑ i, c * ((i.val : ℝ) + 1) ^ (-α) * H (w i)) N
      ≤ (1 - Real.log C + lam * α) * (c * N) ^ α⁻¹ + B * (1 + (c * N) ^ α⁻¹ / (α - 1)) := by
  rw [freeEnergy_parts φ hm h0 (fun i => by positivity) hN.le]
  set y := (c * N) ^ α⁻¹
  have y0 : 0 < y := Real.rpow_pos_of_pos (mul_pos hc hN) _
  have B0 : 0 ≤ B := by
    have ⟨w⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure φ
    exact (h0 w).trans (hB w)
  have lC : 0 ≤ 1 - Real.log C := by linarith [Real.log_nonpos hC.le hC1]
  rw [← sum_filter_add_sum_filter_not univ fun i : Fin K => y < (i.val : ℝ) + 1, add_comm]
  refine add_le_add ?_ ?_
  · -- the parts that have been used at least once
    have one : ∀ i ∈ (univ.filter fun i : Fin K => ¬ y < (i.val : ℝ) + 1),
        freeEnergy φ H (N * (c * ((i.val : ℝ) + 1) ^ (-α))) ≤ (1 - Real.log C) + lam * α * Real.log (y / ((i.val : ℝ) + 1)) := fun i hi => by
      have h : (i.val : ℝ) + 1 ≤ y := not_lt.1 (mem_filter.1 hi).2
      have r : 1 ≤ y / ((i.val : ℝ) + 1) := (one_le_div (by positivity)).2 h
      rw [mul_power hc.le hα hN.le]
      refine (freeEnergy_le_log φ hm h0 hC vol (Real.one_le_rpow r (by linarith))).trans (le_of_eq ?_)
      rw [Real.log_rpow (by linarith)]; ring
    refine (sum_le_sum one).trans ?_
    simp only [not_lt]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, card_head y0.le]
    have cnt : ((min K ⌊y⌋₊ : ℕ) : ℝ) ≤ y := le_trans (by exact_mod_cast min_le_right _ _) (Nat.floor_le y0.le)
    have logs : ∑ i : Fin K with (i.val : ℝ) + 1 ≤ y, Real.log (y / ((i.val : ℝ) + 1)) ≤ y := by
      have e : ∑ i : Fin K with (i.val : ℝ) + 1 ≤ y, Real.log (y / ((i.val : ℝ) + 1)) = ∑ n ∈ range (min K ⌊y⌋₊), Real.log (y / ((n : ℝ) + 1)) := by
        rw [sum_filter, Fin.sum_univ_eq_sum_range (fun n => if (n : ℝ) + 1 ≤ y then Real.log (y / ((n : ℝ) + 1)) else 0) K, ← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext n
        rw [mem_filter, mem_range, mem_range, lt_min_iff, ← Nat.succ_le_iff (n := ⌊y⌋₊), Nat.le_floor_iff y0.le]; push_cast; rfl
      rw [e, ← Real.log_prod fun n _ => by positivity, prod_div_distrib, prod_const, card_range]
      have f : ∏ n ∈ range (min K ⌊y⌋₊), ((n : ℝ) + 1) = (min K ⌊y⌋₊).factorial := by
        rw [← prod_range_add_one_eq_factorial]; push_cast; rfl
      rw [f, Real.log_le_iff_le_exp (by positivity)]
      exact Real.pow_div_factorial_le_exp y y0.le _
    calc _ ≤ y * (1 - Real.log C) + lam * α * y :=
          add_le_add (mul_le_mul_of_nonneg_right cnt lC) (mul_le_mul_of_nonneg_left logs (mul_nonneg hlam (by linarith)))
      _ = _ := by ring
  · -- the parts that have hardly been used
    calc _ ≤ ∑ i : Fin K with y < (i.val : ℝ) + 1, (y / ((i.val : ℝ) + 1)) ^ α * B := sum_le_sum fun i _ => by
            rw [mul_power hc.le hα hN.le]; exact freeEnergy_le_mul φ hm h0 hB (by positivity)
      _ = B * ∑ i : Fin K with y < (i.val : ℝ) + 1, (y / ((i.val : ℝ) + 1)) ^ α := by rw [← sum_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (tail_sum_le hα y0 K) B0

/-- **`lam * log N` becomes a power of `N`,** lower half: each of the first `(c * N) ^ (1 / α)` parts adds at least the free energy of one example. -/
public theorem le_freeEnergy_power {K : ℕ} (hm : Measurable H) (h0 : ∀ w, 0 ≤ H w) {c α N : ℝ} (hc : 0 < c) (hα : 1 < α) (hN : 0 < N) :
    (min K ⌊(c * N) ^ α⁻¹⌋₊ : ℕ) * freeEnergy φ H 1
      ≤ freeEnergy (Measure.pi fun _ : Fin K => φ) (fun w => ∑ i, c * ((i.val : ℝ) + 1) ^ (-α) * H (w i)) N := by
  rw [freeEnergy_parts φ hm h0 (fun i => by positivity) hN.le]
  have y0 : 0 ≤ (c * N) ^ α⁻¹ := by positivity
  rw [← card_head y0 K, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · rw [mul_power hc.le hα hN.le]
    exact freeEnergy_mono φ hm h0 zero_le_one (Real.one_le_rpow ((one_le_div (by positivity)).2 h) (by linarith))
  · exact freeEnergy_nonneg φ hm h0 (by positivity)

/-- **With a fixed number of parts the logarithm comes back:** at most `K * (lam * log N)` and a constant, once every part has been used. -/
public theorem freeEnergy_le_log_of_parts {K : ℕ} (hm : Measurable H) (h0 : ∀ w, 0 ≤ H w) {C lam : ℝ} (hC : 0 < C) (hlam : 0 ≤ lam)
    (vol : ∀ ε, 0 < ε → ε ≤ 1 → C * ε ^ lam ≤ φ.real {w | H w ≤ ε}) {f : Fin K → ℝ} (hf : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) {N : ℝ} (hN : 0 < N)
    (used : ∀ i, 1 ≤ N * f i) :
    freeEnergy (Measure.pi fun _ : Fin K => φ) (fun w => ∑ i, f i * H (w i)) N ≤ K * (1 - Real.log C + lam * Real.log N) := by
  rw [freeEnergy_parts φ hm h0 hf hN.le]
  calc _ ≤ ∑ _i : Fin K, (1 - Real.log C + lam * Real.log N) := sum_le_sum fun i _ =>
        (freeEnergy_le_log φ hm h0 hC vol (used i)).trans (by
          have := Real.log_le_log (by linarith [used i]) (mul_le_of_le_one_right hN.le (hf1 i))
          nlinarith)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Parameters

end AISafetyAtlas.Learning.FreeEnergyScaling

module

public import AISafetyAtlas.Learning.WeightCapacity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Bounds.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The price of memory: what one more bit and one more use are worth

A model with a limited memory learns random facts that are used at different frequencies, see `AISafetyAtlas.Learning.WeightCapacity`. A price `t` separates the facts worth storing, used at least `t`, from the others.

**Memory.**

* `isLeast_of_price` -- the best model stores the facts above the price.
* `memory_worth_le` -- **one more nat of memory lowers the loss by at most `t`, and one nat less raises it by at least `t`,** for every way of training.
* `isLeast_insert` -- memory for the next fact `j` lowers the best loss by exactly its frequency `f j` for each nat.
* `price_antitone`, `power_law_price` -- the price falls as memory grows. If use falls like `i ^ (-α)`, the price with memory for `m` facts is `c * m ^ (-α)`.

**Use.**

* `isLeast_of_use` -- **the loss rises with the use of a fact only up to the price.** Below it the memory does not change and every use is lost. At the price the fact enters and the fact that is used least leaves. From then on more use costs nothing.
* `above_price_le`, `below_price_le` -- the same for every model near the best, not only for the best one. If its loss is within `g` of the bound at the price `t`, it knows a fact used `t + δ` up to `g / δ`, and it saves at most `g / δ` on a fact used `t - δ`.

So an actor who can raise the frequency of a text changes what a good model stores only by crossing the price, and near the price a small change is enough.

## Scope

* The facts are independent, and the statements are about the best model or models near it. That training comes near the best is not claimed.
* `isLeast_of_use` is for facts of equal size, `isLeast_of_price` for memories that hold a whole number of facts. The bounds `memory_worth_le`, `above_price_le` and `below_price_le` hold for all sizes.
* Frequencies are weights in the loss. They need not add up to one, so raising one does not lower the others.

## Provenance

This is the greedy solution of the fractional knapsack problem (G. Dantzig, 1957) and its dual price, with a proof that no way of storing does better. J. Huang and others, *Why larger models learn more* (arXiv:2605.29548), Theorem 3, prove for a linear model with a
narrow layer that the best model keeps the features with the largest product of frequency and strength.
-/

namespace AISafetyAtlas.Learning.MemoryPrice

open Finset WeightCapacity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-! ### What a good model keeps -/

section Slack

variable {W : Type*} [Fintype W] [Nonempty W]

/-- What the use of one fact adds to the distance from the bound of `memory_price_le`. -/
private theorem slack_le (q : W → ∀ i, V i → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (∀ i, V i) → W)
    (pos : ∀ x i, 0 < q (train x) i (x i)) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {t : ℝ} (ht : 0 ≤ t) (a : ι) :
    0 ≤ loss q train a ∧ f a * loss q train a - min (f a) t * Real.log (Fintype.card (V a)) + t * max (Real.log (Fintype.card (V a)) - loss q train a) 0
      ≤ ∑ i, f i * loss q train i - (∑ i, min (f i) t * Real.log (Fintype.card (V i)) - t * Real.log (Fintype.card W)) := by
  classical
  have l0 : ∀ i, 0 ≤ loss q train i := fun i => div_nonneg (sum_nonneg fun x _ => neg_nonneg.2 (Real.log_nonpos (pos x i).le
    ((single_le_sum (f := fun v => q (train x) i v) (fun v _ => h0 _ i v) (mem_univ _)).trans (h1 _ i)))) (Nat.cast_nonneg _)
  let n : ι → ℝ := fun i => Real.log (Fintype.card (V i))
  have n0 : ∀ i, 0 ≤ n i := fun i => Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  let c : ι → ℝ := fun i => f i * loss q train i - min (f i) t * n i + t * max (n i - loss q train i) 0
  have c0 : ∀ i, 0 ≤ c i := fun i => by
    simp only [c]
    rcases le_total (f i) t with g | g <;> rcases le_total (n i) (loss q train i) with k | k
    · rw [min_eq_left g, max_eq_right (by linarith)]; nlinarith [hf i]
    · rw [min_eq_left g, max_eq_left (by linarith)]; nlinarith [hf i]
    · rw [min_eq_right g, max_eq_right (by linarith)]; nlinarith [hf i, l0 i]
    · rw [min_eq_right g, max_eq_left (by linarith)]; nlinarith [hf i, l0 i]
  have s := saving_le q h0 h1 train pos (univ.filter fun i => 0 < n i - loss q train i)
  have e : ∑ i with 0 < n i - loss q train i, (n i - loss q train i) = ∑ i, max (n i - loss q train i) 0 := by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by split_ifs with h; exacts [(max_eq_left h.le).symm, (max_eq_right (not_lt.1 h)).symm]
  have tot : c a ≤ ∑ i, c i := single_le_sum (fun i _ => c0 i) (mem_univ a)
  have s' := mul_le_mul_of_nonneg_left (e.symm.le.trans s) ht
  refine ⟨l0 a, tot.trans ?_⟩
  simp only [c, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp only [n] at s' ⊢
  linarith

/-- **What is used more than the price is kept.** If a model is within `g` of the bound at price `t`, a fact used `t + δ` has an address of at most `g / δ`. -/
public theorem above_price_le (q : W → ∀ i, V i → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (∀ i, V i) → W)
    (pos : ∀ x i, 0 < q (train x) i (x i)) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {t : ℝ} (ht : 0 ≤ t) (a : ι) :
    (f a - t) * loss q train a ≤ ∑ i, f i * loss q train i - (∑ i, min (f i) t * Real.log (Fintype.card (V i)) - t * Real.log (Fintype.card W)) := by
  obtain ⟨_, h⟩ := slack_le q h0 h1 train pos f hf ht a
  refine le_trans ?_ h
  have n0 : 0 ≤ Real.log (Fintype.card (V a)) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have := mul_le_mul_of_nonneg_right (min_le_right (f a) t) n0
  have := mul_le_mul_of_nonneg_left (le_max_left (Real.log (Fintype.card (V a)) - loss q train a) 0) ht
  linarith

/-- **What is used less than the price is dropped.** If a model is within `g` of the bound at price `t`, a fact used `t - δ` has an address of at least its full size minus `g / δ`. -/
public theorem below_price_le (q : W → ∀ i, V i → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (∀ i, V i) → W)
    (pos : ∀ x i, 0 < q (train x) i (x i)) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {t : ℝ} (ht : 0 ≤ t) (a : ι) :
    (t - f a) * (Real.log (Fintype.card (V a)) - loss q train a)
      ≤ ∑ i, f i * loss q train i - (∑ i, min (f i) t * Real.log (Fintype.card (V i)) - t * Real.log (Fintype.card W)) := by
  obtain ⟨_, h⟩ := slack_le q h0 h1 train pos f hf ht a
  refine le_trans ?_ h
  have n0 : 0 ≤ Real.log (Fintype.card (V a)) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have := mul_le_mul_of_nonneg_right (min_le_left (f a) t) n0
  have := mul_le_mul_of_nonneg_left (le_max_left (Real.log (Fintype.card (V a)) - loss q train a) 0) ht
  linarith

end Slack

/-! ### What memory is worth -/

/-- Some model with `M` states has the average address `r`, if the facts are used with the frequencies `f`. -/
@[expose] public def Reach (V : ι → Type*) [∀ i, Fintype (V i)] (f : ι → ℝ) (M : ℕ) (r : ℝ) : Prop :=
  ∃ (q : Fin M → ∀ i, V i → ℝ) (train : (∀ i, V i) → Fin M), (∀ w i v, 0 ≤ q w i v) ∧ (∀ w i, ∑ v, q w i v ≤ 1) ∧
    (∀ x i, 0 < q (train x) i (x i)) ∧ r = ∑ i, f i * loss q train i

private theorem at_price (S : Finset ι) (f : ι → ℝ) {t : ℝ} (hS : ∀ i ∈ S, t ≤ f i) (hn : ∀ i ∉ S, f i ≤ t) (n : ι → ℝ) :
    ∑ i, min (f i) t * n i = ∑ i ∈ Sᶜ, f i * n i + t * ∑ i ∈ S, n i := by
  rw [← sum_add_sum_compl S, add_comm, mul_sum]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [min_eq_left (hn i (mem_compl.1 hi))]
  · exact sum_congr rfl fun i hi => by rw [min_eq_right (hS i hi)]

/-- **One more nat of memory is worth at most the price, and one less costs at least the price.** Let `t` separate the facts of `S`, used at least `t`, from the others, used at most `t`.
Storing `S` loses `∑ i ∉ S, f i * log |V i|`. A model with `M` states loses at least this minus `t` for each nat of memory that it has more. If it has less, it loses at least `t` more for each nat. -/
public theorem memory_worth_le (S : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {t : ℝ} (ht : 0 ≤ t) (hS : ∀ i ∈ S, t ≤ f i) (hn : ∀ i ∉ S, f i ≤ t)
    {M : ℕ} {r : ℝ} (h : Reach V f M r) :
    ∑ i ∈ Sᶜ, f i * Real.log (Fintype.card (V i)) - t * (Real.log M - ∑ i ∈ S, Real.log (Fintype.card (V i))) ≤ r := by
  obtain ⟨q, train, h0, h1, pos, rfl⟩ := h
  have : Nonempty (Fin M) := ⟨train fun i => Classical.arbitrary _⟩
  have b := memory_price_le q h0 h1 train pos f hf ht
  rw [at_price S f hS hn, Fintype.card_fin] at b
  linarith

/-- **The best use of a memory.** With exactly the memory for the facts of `S`, storing them is best if a price separates them from the others. -/
public theorem isLeast_of_price (S : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {t : ℝ} (ht : 0 ≤ t) (hS : ∀ i ∈ S, t ≤ f i) (hn : ∀ i ∉ S, f i ≤ t) :
    IsLeast {r | Reach V f (∏ i ∈ S, Fintype.card (V i)) r} (∑ i ∈ Sᶜ, f i * Real.log (Fintype.card (V i))) := by
  classical
  have lg : Real.log (∏ i ∈ S, Fintype.card (V i) : ℕ) = ∑ i ∈ S, Real.log (Fintype.card (V i)) := by
    rw [Nat.cast_prod, Real.log_prod fun i _ => by exact_mod_cast Fintype.card_ne_zero]
  have card : Fintype.card (∀ i : S, V i) = ∏ i ∈ S, Fintype.card (V i) := by
    rw [Fintype.card_pi, ← prod_coe_sort S fun i => Fintype.card (V i)]
  constructor
  · obtain ⟨q, train, h0, h1, pos, e⟩ := price_attained (V := V) S f hS hn
    let g := Fintype.equivFinOfCardEq card
    refine ⟨fun w => q (g.symm w), fun x => g (train x), fun w => h0 _, fun w => h1 _, fun x i => by simpa using pos x i, ?_⟩
    have : ∀ i, loss (fun w => q (g.symm w)) (fun x => g (train x)) i = loss q train i := fun i => by simp [loss]
    simp only [this]
    rw [e, at_price S f hS hn, card, lg]; ring
  · intro r h
    have := memory_worth_le S f hf ht hS hn h
    rw [lg] at this
    linarith

/-- **The price of the next fact is its frequency.** Memory for one more fact `j`, the most used of those not stored, lowers the best loss by exactly `f j` for each nat. -/
public theorem isLeast_insert (S : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {j : ι} (hj : j ∉ S) (hS : ∀ i ∈ S, f j ≤ f i) (hn : ∀ i ∉ S, f i ≤ f j) :
    IsLeast {r | Reach V f (∏ i ∈ insert j S, Fintype.card (V i)) r} (∑ i ∈ Sᶜ, f i * Real.log (Fintype.card (V i)) - f j * Real.log (Fintype.card (V j))) := by
  have h := isLeast_of_price (V := V) (insert j S) f hf (hf j) (fun i hi => by
    rcases mem_insert.1 hi with rfl | hi; exacts [le_rfl, hS i hi]) fun i hi => hn i fun h => hi (mem_insert_of_mem h)
  have e : ∑ i ∈ Sᶜ, f i * Real.log (Fintype.card (V i)) = f j * Real.log (Fintype.card (V j)) + ∑ i ∈ (insert j S)ᶜ, f i * Real.log (Fintype.card (V i)) := by
    rw [compl_insert, add_sum_erase Sᶜ (fun i => f i * Real.log (Fintype.card (V i))) (mem_compl.2 hj)]
  rwa [e, add_sub_cancel_left]

omit [Fintype ι] [DecidableEq ι] in
/-- **The price falls as memory grows.** If the price `t` separates the facts of `S` from the rest, `t'` those of `S'`, and `S'` needs more memory, then `t' ≤ t`. -/
public theorem price_antitone (S S' : Finset ι) (f n : ι → ℝ) (n0 : ∀ i, 0 ≤ n i) {t t' : ℝ} (hn : ∀ i ∉ S, f i ≤ t) (hS' : ∀ i ∈ S', t' ≤ f i)
    (more : ∑ i ∈ S, n i < ∑ i ∈ S', n i) : t' ≤ t := by
  have : ¬ S' ⊆ S := fun h => absurd (sum_le_sum_of_subset_of_nonneg h fun i _ _ => n0 i) (not_le.2 more)
  obtain ⟨j, hj, hjS⟩ := not_subset.1 this
  exact (hS' j hj).trans (hn j hjS)

/-- **With a power law of use, the price is a power of the memory.** If the fact in place `i` is used `c * i ^ (-α)` and there is memory for `m` facts of `L` nats, one more nat is worth at most `c * m ^ (-α)`. -/
public theorem power_law_price {K : ℕ} {V : Fin K → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {c α L : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α)
    (size : ∀ i, Real.log (Fintype.card (V i)) = L) {m : ℕ} (m0 : 0 < m) (hm : m ≤ K) {M : ℕ} {r : ℝ}
    (h : Reach V (fun i : Fin K => c * ((i.val : ℝ) + 1) ^ (-α)) M r) :
    (∑ i : Fin K with m ≤ i.val, c * ((i.val : ℝ) + 1) ^ (-α)) * L - c * (m : ℝ) ^ (-α) * (Real.log M - m * L) ≤ r := by
  have mp : (0 : ℝ) < m := by exact_mod_cast m0
  have b := memory_worth_le (univ.filter fun i : Fin K => i.val < m) _ (fun i => by positivity) (t := c * (m : ℝ) ^ (-α)) (by positivity)
    (fun i hi => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (mem_filter.1 hi).2) (by linarith)) hc)
    (fun i hi => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos mp (by
      have : m ≤ i.val := by simpa using hi
      have : (m : ℝ) ≤ i.val := by exact_mod_cast this
      linarith) (by linarith)) hc) h
  have e : (univ.filter fun i : Fin K => i.val < m)ᶜ = univ.filter fun i : Fin K => m ≤ i.val := by ext i; simp
  simp only [size, ← sum_mul, sum_const, nsmul_eq_mul] at b
  rwa [e, Fin.card_filter_val_lt, min_eq_right hm] at b

/-! ### What use is worth -/

/-- **The loss rises with the use of a fact only up to the price.** All facts have `v` values, and there is memory for as many facts as `S` has. Without the fact `a`, the best is to store `S`, and `j` is the fact
of `S` that is used least. If `a` is used with the frequency `x`, the best loss is a constant plus `min x (f j) * log v`. Up to `f j` nothing in the memory changes and all use of `a` is lost.
From `f j` on, `a` takes the place of `j`. -/
public theorem isLeast_of_use (S : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {a j : ι} (ha : a ∉ S) (hj : j ∈ S) (hS : ∀ i ∈ S, f j ≤ f i)
    (hn : ∀ i ∉ S, i ≠ a → f i ≤ f j) {v : ℕ} (size : ∀ i, Fintype.card (V i) = v) {x : ℝ} (hx : 0 ≤ x) :
    IsLeast {r | Reach V (Function.update f a x) (v ^ #S) r} ((∑ i ∈ Sᶜ.erase a, f i) * Real.log v + min x (f j) * Real.log v) := by
  have f0 : ∀ i, 0 ≤ Function.update f a x i := fun i => by
    by_cases h : i = a
    · subst h; simpa using hx
    · simpa [h] using hf i
  have ne : ∀ i ∈ S, i ≠ a := fun i hi h => ha (h ▸ hi)
  rcases le_total x (f j) with h | h
  · have b := isLeast_of_price (V := V) S _ f0 (hf j) (fun i hi => by simpa [ne i hi] using hS i hi) fun i hi => by
      by_cases k : i = a
      · subst k; simpa using h
      · simpa [k] using hn i hi k
    simp only [size, prod_const, ← sum_mul] at b
    rw [← add_sum_erase _ _ (mem_compl.2 ha), Function.update_self, sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_erase hi) x f] at b
    rw [min_eq_left h, ← add_mul, add_comm]; exact b
  · have aj : a ∉ S.erase j := fun h => ha (mem_of_mem_erase h)
    have b := isLeast_of_price (V := V) (insert a (S.erase j)) _ f0 (hf j) (fun i hi => by
        rcases mem_insert.1 hi with rfl | hi
        · simpa using h
        · have := mem_of_mem_erase hi; simpa [ne i this] using hS i this) fun i hi => by
      have k : i ≠ a := fun k => hi (k ▸ mem_insert_self _ _)
      rw [Function.update_of_ne k]
      by_cases l : i = j
      · rw [l]
      · exact hn i (fun h => hi (mem_insert_of_mem (mem_erase.2 ⟨l, h⟩))) k
    have cs : #(insert a (S.erase j)) = #S := by rw [card_insert_of_notMem aj, card_erase_add_one hj]
    have e : (insert a (S.erase j))ᶜ = insert j (Sᶜ.erase a) := by
      ext i
      simp only [mem_compl, mem_insert, mem_erase]
      by_cases h1 : i = j
      · subst h1; simp [ne i hj]
      · simp [h1]
    simp only [size, prod_const, ← sum_mul, cs, e] at b
    rw [sum_insert (fun h => (mem_compl.1 (mem_of_mem_erase h)) hj), Function.update_of_ne (ne j hj),
      sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_erase (by simpa using hi : i ∈ Sᶜ.erase a)) x f] at b
    rw [min_eq_right h, ← add_mul, add_comm]; exact b

end AISafetyAtlas.Learning.MemoryPrice

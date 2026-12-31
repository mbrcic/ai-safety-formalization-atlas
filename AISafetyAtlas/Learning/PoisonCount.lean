module

public import AISafetyAtlas.Learning.MemoryPrice

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How many copies of a planted text a model needs to see

An actor plants `m` copies of a text among `N` examples. When does a good model store it? This is `AISafetyAtlas.Learning.MemoryPrice` with the counts in the examples as weights.

* `isLeast_of_copies` -- **the price in copies.** The best model stores the text from `N` times the price of memory on, and not before.
* `copies_le` -- the same for every model near the best, with an explicit error.

Arithmetic on the defined formula `copies` for the price in copies, where use falls like `i ^ (-α)`:

* `copies_mul` -- with a fixed memory, the copies needed grow in proportion to the data.
* `copies_balanced` -- they are constant if the data grows like `k ^ α` in the memory `k`.
* `copies_proportional` -- they fall like `k ^ (1 - α)` if the data grows in proportion to the memory.

## Relation to experiments

A. Souly and others, *Poisoning attacks on LLMs require a near-constant number of poison samples* (arXiv:2510.07192), find that 250 documents are enough and 100 are not, for models from 600M to 13B parameters with data in proportion to their size, and also if the data for the models with 600M and 2B parameters is halved or doubled.
**The price of memory alone does not explain this.** By `copies_mul` the number should change by a factor of four between half and double the data. So these experiments are not explained by a limit on memory alone.
What the theorems do say is that, with data in proportion to the size, a lack of memory protects a large model less than a small one.

## Scope

* Independent texts of equal size. The best model for the examples is meant, not what gradient descent finds. The formulas for `copies` treat the memory as a real number of texts.
* The model treats the poison as `m` copies of one text. Souly and others use distinct documents that share one trigger rule. Read with `AISafetyAtlas.Learning.SharedRules`, the rule is priced by the use of all these documents together, and the number of
  documents needed is still `N` times the price, so it is still linear in `N` at a fixed memory.

## Provenance

A corollary of the knapsack argument in `MemoryPrice`.
-/

namespace AISafetyAtlas.Learning.PoisonCount

open Finset WeightCapacity MemoryPrice

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-- **How many copies of a text a good model needs to see.** The clean text `i` occurs `N * g i` times among the examples, and `a` occurs `m` times. If all texts have `v` values, the memory holds the texts of `S`, and `j` is the text of `S` with the smallest use, then
the least total loss on the examples is a constant plus `min m (N * g j) * log v`. So the best model stores `a` from `N * g j` copies on. -/
public theorem isLeast_of_copies (S : Finset ι) {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) {a j : ι} (ha : a ∉ S) (hj : j ∈ S) (hS : ∀ i ∈ S, g j ≤ g i) (hn : ∀ i ∉ S, i ≠ a → g i ≤ g j)
    {v : ℕ} (size : ∀ i, Fintype.card (V i) = v) {N m : ℝ} (hN : 0 ≤ N) (hm : 0 ≤ m) :
    IsLeast {r | Reach V (Function.update (fun i => N * g i) a m) (v ^ #S) r} ((∑ i ∈ Sᶜ.erase a, N * g i) * Real.log v + min m (N * g j) * Real.log v) :=
  isLeast_of_use S (fun i => N * g i) (fun i => mul_nonneg hN (hg i)) ha hj (fun i hi => mul_le_mul_of_nonneg_left (hS i hi) hN) (fun i hi k => mul_le_mul_of_nonneg_left (hn i hi k) hN) size hm

/-- **Every model near the best stores a text with more copies than the price, and drops one with fewer.** `t` is the price for the frequencies, so `N * t` is the price in copies. `G` is how far the total loss on the examples is above the bound at this price. -/
public theorem copies_le {W : Type*} [Fintype W] [Nonempty W] (q : W → ∀ i, V i → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1)
    (train : (∀ i, V i) → W) (pos : ∀ x i, 0 < q (train x) i (x i)) {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) (a : ι) {N m t G : ℝ} (hN : 0 ≤ N) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (near : ∑ i, Function.update (fun i => N * g i) a m i * loss q train i
      ≤ ∑ i, min (Function.update (fun i => N * g i) a m i) (N * t) * Real.log (Fintype.card (V i)) - N * t * Real.log (Fintype.card W) + G) :
    (m - N * t) * loss q train a ≤ G ∧ (N * t - m) * (Real.log (Fintype.card (V a)) - loss q train a) ≤ G := by
  have f0 : ∀ i, 0 ≤ Function.update (fun i => N * g i) a m i := fun i => by
    by_cases h : i = a
    · subst h; simpa using hm
    · simpa [h] using mul_nonneg hN (hg i)
  have A := above_price_le q h0 h1 train pos _ f0 (mul_nonneg hN ht) a
  have B := below_price_le q h0 h1 train pos _ f0 (mul_nonneg hN ht) a
  rw [Function.update_self] at A B
  exact ⟨by linarith, by linarith⟩

/-- The price in copies: `N` examples, clean texts used `c * i ^ (-α)`, and memory for `k` texts. -/
@[expose] public noncomputable def copies (c α N k : ℝ) : ℝ := N * (c * k ^ (-α))

/-- **With a fixed memory the number of copies grows with the data.** Arithmetic on the defined formula `copies`. -/
public theorem copies_mul (c α N k r : ℝ) : copies c α (r * N) k = r * copies c α N k := by rw [copies, copies]; ring

/-- **It is constant if the data grows like `k ^ α`.** Then the price of memory and the rarest text that the examples show move together. Arithmetic on the defined formula `copies`. -/
public theorem copies_balanced {c α B k : ℝ} (hc : c ≠ 0) (hk : 0 < k) : copies c α (B / c * k ^ α) k = B := by
  rw [copies, Real.rpow_neg hk.le]; field_simp [(Real.rpow_pos_of_pos hk α).ne']

/-- **It falls if the data grows in proportion to the memory.** With `N = b * k` it is `b * c * k ^ (1 - α)`, so a larger model needs fewer copies. Arithmetic on the defined formula `copies`. -/
public theorem copies_proportional {c α b k : ℝ} (hk : 0 < k) : copies c α (b * k) k = b * c * k ^ (1 - α) := by
  rw [copies, Real.rpow_sub hk, Real.rpow_one, Real.rpow_neg hk.le]; ring

end AISafetyAtlas.Learning.PoisonCount

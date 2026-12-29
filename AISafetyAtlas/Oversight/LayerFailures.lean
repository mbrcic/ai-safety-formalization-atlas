module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

import AISafetyAtlas.Knowledge.MeasuredRates
import Mathlib.Tactic

/-!
# How likely is it that all layers fail?

A safety case has several layers, and harm needs all of them to fail. Tests show how often each layer fails, and how often each pair fails together. The
chance that all fail is often too small to measure, and is then computed as if the layers were independent. Can this be right?

* `star_le` -- **the pairs give a floor for the chance that all fail.** For `k` layers it is at least the sum of the rates of the pairs with one chosen
  layer, less `k - 2` times the rate of that layer.
* `independence_impossible` -- so if the product of the rates is below this floor, independence is not just doubtful: no law has these pairs and this product.
* `triple_iff` -- **for three layers the possible chances form an interval with known ends,** and each point in it has a law.
* `exists_joint_price` -- **each true floor from measured joint failures is a price list:** a constant plus multiples of the measured rates, and it holds for every law.
* `star_le_measured` -- if each rate is off by at most `δ`, the floor goes down by at most `(2 k - 3) δ`.
* `both_guesses_fail` -- each layer fails at 20 percent and each pair at 12 percent. Independence says 0.8 percent. The usual repair, the product of the pairs
  over the product of the rates, says 21.6 percent. Both are impossible: the chance is between 4 and 12 percent.

## Scope

* **The floor is of use if the pairs come from separate tests,** or from published rates without the raw data. If all layers were tested on the same cases,
  count the cases in which all failed: this count is never below the floor, as the frequencies in the data are a law themselves.
* The rates are for one population of cases, for example attacks of one kind.
* `δ` is a limit that holds for all rates at once. How many cases give such a limit is not treated.
* For more than three layers better bounds from all pairs exist. `exists_joint_price` says that each floor that follows from the rates of pairs,
  or of larger groups, is a constant plus multiples of these rates, so a linear program finds the best one.
* The floor is empty if pairs seldom fail together. It then says nothing for or against independence.

## Provenance

These bounds are old: G. Boole; T. Hailperin (1965); and D. Hunter (1976), whose bound for a tree of pairs contains the case of one layer and its pairs. No novelty is claimed.
-/

namespace AISafetyAtlas.Oversight.LayerFailures

open Finset AISafetyAtlas.Knowledge.MeasuredRates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A law of the failures: `w A` is the chance that exactly the layers in `A` fail. -/
@[expose] public def IsLaw (w : Finset ι → ℝ) : Prop := (∀ A, 0 ≤ w A) ∧ ∑ A, w A = 1

/-- The chance that at least the layers in `B` fail. -/
@[expose] public def fail (w : Finset ι → ℝ) (B : Finset ι) : ℝ := ∑ A with B ⊆ A, w A

/-- **A floor from the pairs with the layer `i`.** -/
public theorem star_le {w : Finset ι → ℝ} (h : IsLaw w) (i : ι) :
    ∑ j ∈ univ.erase i, fail w {i, j} - (Fintype.card ι - 2) * fail w {i} ≤ fail w univ := by
  have e : ∀ B, fail w B = ∑ A, w A * (if B ⊆ A then 1 else 0) := fun B => by rw [fail, sum_filter]; simp
  simp only [e]
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun A _ => ?_
  rw [← mul_sum]
  have key : ∑ j ∈ univ.erase i, (if {i, j} ⊆ A then (1 : ℝ) else 0) - (Fintype.card ι - 2) * (if {i} ⊆ A then 1 else 0) ≤
      if univ ⊆ A then 1 else 0 := by
    by_cases hi : i ∈ A
    · have c : ∑ j ∈ univ.erase i, (if {i, j} ⊆ A then (1 : ℝ) else 0) = #(A.erase i) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext j; simp [insert_subset_iff, hi]
      have c2 : (#(A.erase i) : ℝ) + 1 = #A := by exact_mod_cast card_erase_add_one hi
      rw [c, if_pos (singleton_subset_iff.2 hi)]
      by_cases hA : univ ⊆ A
      · have : (#A : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ A
        rw [if_pos hA]; linarith
      · have : #A < Fintype.card ι := card_lt_univ_of_notMem (x := (not_subset.1 hA).choose) (not_subset.1 hA).choose_spec.2
        have : (#A : ℝ) + 1 ≤ Fintype.card ι := by exact_mod_cast this
        rw [if_neg hA]; linarith
    · rw [sum_eq_zero fun j _ => if_neg fun hs => hi (hs (mem_insert_self _ _)), if_neg fun hs => hi (singleton_subset_iff.1 hs)]
      split_ifs <;> norm_num
  calc _ = w A * (∑ j ∈ univ.erase i, (if {i, j} ⊆ A then (1 : ℝ) else 0) - (Fintype.card ι - 2) * (if {i} ⊆ A then 1 else 0)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (h.1 A)

/-- **Independence can be impossible.** If the product of the rates is below the floor, it is not the chance that all layers fail. -/
public theorem independence_impossible {w : Finset ι → ℝ} (h : IsLaw w) (i : ι)
    (low : ∏ j, fail w {j} < ∑ j ∈ univ.erase i, fail w {i, j} - (Fintype.card ι - 2) * fail w {i}) : fail w univ ≠ ∏ j, fail w {j} :=
  (low.trans_le (star_le h i)).ne'

/-- **The floor with measured rates.** `r i` and `s j` are measured values of the rate of the layer `i` and of its pairs, off by at most `δ`. -/
public theorem star_le_measured {w : Finset ι → ℝ} (h : IsLaw w) (i : ι) (two : 2 ≤ Fintype.card ι) {δ r : ℝ} {s : ι → ℝ} (hr : |r - fail w {i}| ≤ δ)
    (hs : ∀ j ≠ i, |s j - fail w {i, j}| ≤ δ) :
    ∑ j ∈ univ.erase i, s j - (Fintype.card ι - 2) * r - (2 * Fintype.card ι - 3) * δ ≤ fail w univ := by
  refine le_trans ?_ (star_le h i)
  have two' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast two
  have a : ∑ j ∈ univ.erase i, s j ≤ ∑ j ∈ univ.erase i, fail w {i, j} + (Fintype.card ι - 1) * δ := by
    have c : (#(univ.erase i) : ℝ) = Fintype.card ι - 1 := by
      have := card_erase_add_one (mem_univ i)
      rw [card_univ] at this
      have : (#(univ.erase i) : ℝ) + 1 = Fintype.card ι := by exact_mod_cast this
      linarith
    rw [← c, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun j hj => by linarith [(abs_le.1 (hs j (ne_of_mem_erase hj))).2]
  have b := mul_le_mul_of_nonneg_left (show fail w {i} - δ ≤ r by linarith [(abs_le.1 hr).1]) (sub_nonneg.2 two')
  linarith

/-- The sum over all sets of failures of three layers. -/
private theorem sum_three (g : Finset (Fin 3) → ℝ) : ∑ A, g A = g ∅ + g {0} + g {1} + g {2} + g {0, 1} + g {0, 2} + g {1, 2} + g {0, 1, 2} := by
  have all : (univ : Finset (Finset (Fin 3))) = {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  rw [all, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring

/-- The rates of three layers as sums of the chances of the sets. -/
private theorem fail_three (w : Finset (Fin 3) → ℝ) : fail w {0} = w {0} + w {0, 1} + w {0, 2} + w {0, 1, 2} ∧
    fail w {1} = w {1} + w {0, 1} + w {1, 2} + w {0, 1, 2} ∧ fail w {2} = w {2} + w {0, 2} + w {1, 2} + w {0, 1, 2} ∧
    fail w {0, 1} = w {0, 1} + w {0, 1, 2} ∧ fail w {0, 2} = w {0, 2} + w {0, 1, 2} ∧ fail w {1, 2} = w {1, 2} + w {0, 1, 2} ∧
    fail w univ = w {0, 1, 2} := by
  simp only [fail, sum_filter, sum_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp (decide := true)

/-- **Three layers: exactly these chances are possible.** `p`, `q`, `r` are the rates of the layers, `pq`, `pr`, `qr` those of the pairs, and `x` is the
chance that all three fail. -/
public theorem triple_iff (p q r pq pr qr x : ℝ) :
    (∃ w : Finset (Fin 3) → ℝ, IsLaw w ∧ fail w {0} = p ∧ fail w {1} = q ∧ fail w {2} = r ∧ fail w {0, 1} = pq ∧ fail w {0, 2} = pr ∧
      fail w {1, 2} = qr ∧ fail w univ = x) ↔
    (0 ≤ x ∧ pq + pr - p ≤ x ∧ pq + qr - q ≤ x ∧ pr + qr - r ≤ x) ∧ x ≤ pq ∧ x ≤ pr ∧ x ≤ qr ∧ x ≤ 1 - p - q - r + pq + pr + qr := by
  constructor
  · rintro ⟨w, ⟨w0, w1⟩, h⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fail_three w
    rw [f1, f2, f3, f4, f5, f6, f7] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rw [sum_three] at w1
    have := w0 ∅; have := w0 {0}; have := w0 {1}; have := w0 {2}
    have := w0 {0, 1}; have := w0 {0, 2}; have := w0 {1, 2}; have := w0 {0, 1, 2}
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩
    let w : Finset (Fin 3) → ℝ := fun A => if 0 ∈ A then (if 1 ∈ A then (if 2 ∈ A then x else pq - x) else (if 2 ∈ A then pr - x else p - pq - pr + x))
      else (if 1 ∈ A then (if 2 ∈ A then qr - x else q - pq - qr + x) else (if 2 ∈ A then r - pr - qr + x else 1 - p - q - r + pq + pr + qr - x))
    have v0 : w ∅ = 1 - p - q - r + pq + pr + qr - x := by simp [w]
    have v1 : w {0} = p - pq - pr + x := by simp (decide := true) [w]
    have v2 : w {1} = q - pq - qr + x := by simp (decide := true) [w]
    have v3 : w {2} = r - pr - qr + x := by simp (decide := true) [w]
    have v4 : w {0, 1} = pq - x := by simp (decide := true) [w]
    have v5 : w {0, 2} = pr - x := by simp (decide := true) [w]
    have v6 : w {1, 2} = qr - x := by simp (decide := true) [w]
    have v7 : w {0, 1, 2} = x := by simp (decide := true) [w]
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fail_three w
    refine ⟨w, ⟨fun A => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [w]; split_ifs <;> linarith
    · rw [sum_three, v0, v1, v2, v3, v4, v5, v6, v7]; ring
    · rw [f1, v1, v4, v5, v7]; ring
    · rw [f2, v2, v4, v6, v7]; ring
    · rw [f3, v3, v5, v6, v7]; ring
    · rw [f4, v4, v7]; ring
    · rw [f5, v5, v7]; ring
    · rw [f6, v6, v7]; ring
    · rw [f7, v7]

/-- **Independence and the usual repair can both be impossible.** -/
public theorem both_guesses_fail {w : Finset (Fin 3) → ℝ} (h : IsLaw w) (one : ∀ i, fail w {i} = 1 / 5) (two : ∀ i j, i ≠ j → fail w {i, j} = 3 / 25) :
    1 / 25 ≤ fail w univ ∧ fail w univ ≤ 3 / 25 ∧ (1 / 5 : ℝ) ^ 3 < 1 / 25 ∧ (3 / 25 : ℝ) < (3 / 25) ^ 3 / (1 / 5) ^ 3 := by
  obtain ⟨⟨-, a, -, -⟩, b, -⟩ := (triple_iff _ _ _ _ _ _ _).1 ⟨w, h, one 0, one 1, one 2, two 0 1 (by decide), two 0 2 (by decide), two 1 2 (by decide), rfl⟩
  exact ⟨by linarith, b, by norm_num, by norm_num⟩

/-- **A floor from measured joint failures has a price list.** Measured is how often all layers in `B k` fail together, for some sets `B k` of one, two or more layers. If
all laws with these rates have a chance above `v` that all layers fail, then a constant plus multiples of the rates is above `v` too, and is a floor for every law. So
the search for the best floor is a linear program. -/
public theorem exists_joint_price {κ : Type*} [Fintype κ] (B : κ → Finset ι) {c : κ → ℝ} (h : ∃ w, IsLaw w ∧ ∀ k, fail w (B k) = c k) {v : ℝ}
    (floor : ∀ w, IsLaw w → (∀ k, fail w (B k) = c k) → v < fail w univ) :
    ∃ (a : ℝ) (b : κ → ℝ), v < a + ∑ k, b k * c k ∧ ∀ w, IsLaw w → a + ∑ k, b k * fail w (B k) ≤ fail w univ := by
  have e (w : Finset ι → ℝ) (C : Finset ι) : mean w (fun A => if C ⊆ A then 1 else 0) = fail w C := by simp [mean, fail, sum_filter]
  have neg (w g : Finset ι → ℝ) : mean w (fun A => -g A) = -mean w g := by simp [mean]
  have fits (w : Finset ι → ℝ) (d : κ → ℝ) : Fits w (fun k A => if B k ⊆ A then 1 else 0) d ↔ IsLaw w ∧ ∀ k, fail w (B k) = d k :=
    ⟨fun h => ⟨⟨h.nonneg, h.total⟩, fun k => (e w (B k)).symm.trans (h.rate k)⟩, fun h => ⟨h.1.1, h.1.2, fun k => (e w (B k)).trans (h.2 k)⟩⟩
  have flip (a : ℝ) (b d : κ → ℝ) : -a + ∑ k, -b k * d k = -(a + ∑ k, b k * d k) := by simp only [neg_mul, sum_neg_distrib]; ring
  obtain ⟨w₀, h₀⟩ := h
  obtain ⟨a, b, cover, low⟩ := exists_price (g := fun A => -(if univ ⊆ A then (1 : ℝ) else 0)) ⟨w₀, (fits w₀ c).2 h₀⟩ (v := -v) (fun w hw => by
    have := floor w ((fits w c).1 hw).1 ((fits w c).1 hw).2
    rw [neg w (fun A => if univ ⊆ A then 1 else 0), e w univ]; exact neg_lt_neg this)
  refine ⟨-a, fun k => -b k, by rw [flip]; linarith, fun w hw => ?_⟩
  have := mean_le_price ((fits w fun k => fail w (B k)).2 ⟨hw, fun _ => rfl⟩) cover
  rw [neg w (fun A => if univ ⊆ A then 1 else 0), e w univ] at this
  rw [flip]; linarith

end AISafetyAtlas.Oversight.LayerFailures

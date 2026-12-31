module

public import AISafetyAtlas.Learning.ErrorOverAllBudgets
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Keep the parities of lowest and highest degree

The mean over all inputs of a product of random functions of `n` bits is estimated step by step, and after each factor only some parities are kept. If the second moments of the factors do not change when bits are flipped or moved, it is enough to keep the parities that look at the fewest or at the most bits.
No weight has to be computed.

* `Extreme` -- the kept parities are at least as close to degree `0` or `n` as those that are dropped. There is such a set of every size (`exists_extreme`).
* `card_le_of_extreme` -- if at most `2 ^ ((1 - δ) n)` parities are kept, each degree that is dropped has at least a fixed share of their number. The share depends on `δ` only.
* `error_extreme` -- **the mean squared error is at most `K / m` times the product of the mean squares of the factors** when `m` parities are kept, as for `m` samples, for any number of factors. The constant `K` depends on `δ` only.

## Provenance

W. Wu, *Products of symmetric random functions* (Alignment Research Center, 2026), section 2.5, which states this for random clauses of three literals; the case of clauses is `AISafetyAtlas.Examples.Learning.RandomLiterals`. Print orders whole degrees and applies its Theorem 20 and Example 19. Here a degree may be kept in part.
-/

namespace AISafetyAtlas.Learning.ExtremeDegrees

open MeasureTheory Finset AISafetyAtlas.Learning.StepwiseSimplification AISafetyAtlas.Learning.ErrorOverAllBudgets

variable {n : ℕ}

/-- How far the degree of `S` is from `0` and `n`: the smaller of the two distances. -/
@[expose] public def depth (S : Fin n → ZMod 2) : ℕ := min (degree S) (n - degree S)

/-- The parities in `C` have the lowest and highest degrees. -/
@[expose] public def Extreme (C : Finset (Fin n → ZMod 2)) : Prop := ∀ S ∈ C, ∀ T ∉ C, depth S ≤ depth T

private theorem degree_le (S : Fin n → ZMod 2) : degree S ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- There are such sets of every size. -/
public theorem exists_extreme (n : ℕ) {m : ℕ} (hm : m ≤ 2 ^ n) : ∃ C : Finset (Fin n → ZMod 2), #C = m ∧ Extreme C := by
  induction m with
  | zero => exact ⟨∅, rfl, by simp [Extreme]⟩
  | succ m ih =>
    obtain ⟨C, c, hC⟩ := ih (by omega)
    have ne : (Cᶜ).Nonempty := by
      rw [← card_pos, card_compl, c]
      simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]; omega
    obtain ⟨T, hT, low⟩ := exists_min_image Cᶜ depth ne
    refine ⟨insert T C, by rw [card_insert_of_notMem (mem_compl.1 hT), c], fun S hS R hR => ?_⟩
    have hR' : R ∉ C := fun h => hR (mem_insert_of_mem h)
    rcases mem_insert.1 hS with rfl | hS
    exacts [low R (mem_compl.2 hR'), hC S hS R hR']

private theorem choose_mono_left {a b : ℕ} (ab : a ≤ b) (hb : 2 * b ≤ n) : n.choose a ≤ n.choose b := by
  induction b, ab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem choose_depth (S : Fin n → ZMod 2) : n.choose (degree S) = n.choose (depth S) := by
  rw [depth]
  rcases min_choice (degree S) (n - degree S) with h | h <;> rw [h]
  exact (Nat.choose_symm (degree_le S)).symm

private theorem depth_half (S : Fin n → ZMod 2) : 2 * depth S ≤ n := by
  have := degree_le S
  rw [depth]; omega

/-- The parities up to a depth `D`. -/
private theorem card_le_sum {C : Finset (Fin n → ZMod 2)} {D : ℕ} (hC : ∀ S ∈ C, depth S ≤ D) (hD : D ≤ n) : #C ≤ 2 * ∑ d ∈ range (D + 1), n.choose d := by
  have sub : C ⊆ (range (D + 1)).biUnion fun d => ({S | degree S = d} : Finset (Fin n → ZMod 2)) ∪ ({S | degree S = n - d} : Finset (Fin n → ZMod 2)) := fun S hS => by
    have h1 := hC S hS
    have h2 := degree_le S
    simp only [mem_biUnion, mem_union, mem_filter, mem_univ, true_and, mem_range]
    refine ⟨depth S, by omega, ?_⟩
    rcases le_total (degree S) (n - degree S) with h | h
    · exact .inl (min_eq_left h).symm
    · right; rw [depth, min_eq_right h]; omega
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  rw [mul_sum]
  refine sum_le_sum fun d hd => (card_union_le _ _).trans ?_
  rw [card_degree, card_degree, Nat.choose_symm (by have := mem_range.1 hd; omega), two_mul]

/-- While the degrees grow by a factor `α`, the last is a fixed share of all. -/
private theorem sum_choose_le {α : ℝ} (hα : 1 < α) {D : ℕ} (hD : D ≤ n) (grow : α * D ≤ n - D + 1) : (α - 1) * ∑ d ∈ range (D + 1), (n.choose d : ℝ) ≤ α * n.choose D := by
  have key (j : ℕ) (hj : j ≤ D) : (α - 1) * ∑ d ∈ range (j + 1), (n.choose d : ℝ) ≤ α * n.choose j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : (n.choose (j + 1) : ℝ) * (j + 1) = n.choose j * (n - j) := by
        have := Nat.choose_succ_right_eq n j
        rw [← Nat.cast_sub (by omega)]; exact_mod_cast this
      have hj' : (j : ℝ) + 1 ≤ D := by exact_mod_cast hj
      have step : α * n.choose j ≤ n.choose (j + 1) := by
        have a : α * (j + 1) ≤ n - j := by nlinarith
        refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < j + 1 by positivity)
        rw [e]
        calc α * n.choose j * (j + 1) = n.choose j * (α * (j + 1)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)
      rw [sum_range_succ, mul_add]
      have := ih (by omega)
      linarith
  exact key D le_rfl

/-- Where they grow by less, a degree has already a large share of all parities. -/
private theorem two_pow_le {α : ℝ} (hα : 1 < α) {D : ℕ} (hD : 2 * D ≤ n) (slow : n - D + 1 < α * D) : (2 : ℝ) ^ n ≤ (n + 1) * (α ^ n * n.choose (D - 1)) := by
  have D0 : 0 < D := by
    rcases D.eq_zero_or_pos with rfl | h
    · have : (0 : ℝ) ≤ n := n.cast_nonneg
      simp at slow; linarith
    · exact h
  have up (j : ℕ) : (n.choose (D - 1 + j) : ℝ) ≤ α ^ j * n.choose (D - 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rcases le_or_gt n (D - 1 + j) with h | h
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; push_cast; positivity
      · have e : (n.choose (D - 1 + (j + 1)) : ℝ) * (D + j) = n.choose (D - 1 + j) * (n - (D - 1 + j : ℕ)) := by
          have := Nat.choose_succ_right_eq n (D - 1 + j)
          rw [← Nat.cast_sub h.le, ← add_assoc]
          rw [show (D : ℝ) + j = ((D - 1 + j + 1 : ℕ) : ℝ) by rw [show D - 1 + j + 1 = D + j by omega]; push_cast; ring]
          exact_mod_cast this
        have c : ((D - 1 + j : ℕ) : ℝ) = D - 1 + j := by rw [Nat.cast_add, Nat.cast_sub D0]; simp
        have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
        have a : (n : ℝ) - (D - 1 + j : ℕ) ≤ α * (D + j) := by rw [c]; nlinarith
        refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < D + j by positivity)
        rw [e]
        calc _ ≤ (α ^ j * n.choose (D - 1)) * (α * (D + j)) := mul_le_mul ih a (sub_nonneg.2 (by exact_mod_cast h.le)) (by positivity)
          _ = _ := by ring
  have all (d : ℕ) (hd : d ∈ range (n + 1)) : (n.choose d : ℝ) ≤ α ^ n * n.choose (D - 1) := by
    have hd := mem_range.1 hd
    rcases le_total d (D - 1) with h | h
    · have : (n.choose d : ℝ) ≤ n.choose (D - 1) := by exact_mod_cast choose_mono_left h (by omega)
      exact this.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ hα.le))
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (up j).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα.le (by omega)) (Nat.cast_nonneg _))
  calc (2 : ℝ) ^ n = ∑ d ∈ range (n + 1), (n.choose d : ℝ) := by exact_mod_cast (Nat.sum_range_choose n).symm
    _ ≤ _ := (sum_le_card_nsmul _ _ _ all).trans_eq (by rw [card_range, nsmul_eq_mul]; push_cast; ring)

/-- **Each dropped degree has a fixed share.** If `C` has the lowest and highest degrees and at most `2 ^ ((1 - δ) n)` parities, then each degree that is not kept whole has at least `#C / K` parities. The constant `K` depends on `δ` only, and not on the number of bits. -/
public theorem card_le_of_extreme {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (C : Finset (Fin n → ZMod 2)), Extreme C → (#C : ℝ) ≤ 2 ^ ((1 - δ) * n) → ∀ T ∉ C, (#C : ℝ) ≤ K * n.choose (degree T) := by
  set α : ℝ := 2 ^ (δ / 2) with hαd
  have hα : 1 < α := Real.one_lt_rpow (by norm_num) (by positivity)
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ n ≥ n₀, (n : ℝ) + 1 < α ^ n := by
    have := (tendsto_pow_const_div_const_pow_of_one_lt 1 hα).add (tendsto_pow_const_div_const_pow_of_one_lt 0 hα)
    rw [add_zero] at this
    obtain ⟨n₀, h⟩ := Filter.eventually_atTop.1 (this.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
    refine ⟨n₀, fun n hn => ?_⟩
    have := h n hn
    rwa [pow_one, pow_zero, ← add_div, div_lt_one (by positivity)] at this
  have K1 : 0 < 2 * α / (α - 1) := div_pos (by positivity) (sub_pos.2 hα)
  refine ⟨2 * α / (α - 1) + 2 ^ n₀, by positivity, fun n C hC small T hT => ?_⟩
  -- the least depth that is dropped
  obtain ⟨T₀, hT₀, low⟩ := exists_min_image Cᶜ depth ⟨T, mem_compl.2 hT⟩
  set D := depth T₀ with hDd
  have hD : 2 * D ≤ n := depth_half T₀
  have mono : (n.choose D : ℝ) ≤ n.choose (degree T) := by
    rw [choose_depth T]; exact_mod_cast choose_mono_left (low T (mem_compl.2 hT)) (depth_half T)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mono (by positivity))
  rw [add_mul]
  rcases le_or_gt (α * D) (n - D + 1) with g | g
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have a : (#C : ℝ) ≤ 2 * ∑ d ∈ range (D + 1), (n.choose d : ℝ) := by exact_mod_cast card_le_sum (fun S hS => hC S hS T₀ (mem_compl.1 hT₀)) (by omega)
    have b := sum_choose_le hα (by omega) g
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hα)]
    nlinarith [sub_pos.2 hα]
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have D0 : 0 < D := by
      by_contra h
      have z : D = 0 := by omega
      rw [z] at g
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      simp at g; linarith
    -- all parities of a smaller depth are kept
    have kept : n.choose (D - 1) ≤ #C := by
      rw [← card_degree]
      refine card_le_card fun S hS => ?_
      by_contra h
      have := low S (mem_compl.2 h)
      have e : degree S = D - 1 := (mem_filter.1 hS).2
      rw [depth, e] at this; omega
    have two := two_pow_le hα hD g
    have α0 : 0 < α ^ n := by positivity
    have sq : (2 : ℝ) ^ ((1 - δ) * n) * (α ^ n * α ^ n) = 2 ^ n := by
      rw [← Real.rpow_natCast α n, hαd, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_natCast 2 n]
      congr 1; ring
    have lt : n < n₀ := by
      by_contra h
      have big := hn₀ n (not_lt.1 h)
      have c : (n.choose (D - 1) : ℝ) ≤ 2 ^ ((1 - δ) * n) := le_trans (by exact_mod_cast kept) small
      have p : (0 : ℝ) < 2 ^ ((1 - δ) * n) := by positivity
      have : (2 : ℝ) ^ n ≤ (n + 1) * (α ^ n * 2 ^ ((1 - δ) * n)) := two.trans (by gcongr)
      rw [← sq] at this
      nlinarith [mul_pos α0 p]
    have all : (#C : ℝ) ≤ 2 ^ n := by
      have := card_le_univ C
      simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have one : (1 : ℝ) ≤ n.choose D := by exact_mod_cast Nat.choose_pos (by omega)
    calc (#C : ℝ) ≤ 2 ^ n₀ := all.trans (pow_le_pow_right₀ (by norm_num) lt.le)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) one

/-- **As good as samples, with the lowest and highest degrees kept.** The factors are independent random functions of `n` bits, and their second moments do not change if bits are flipped or moved. After factor `i` keep a set `C i` of parities of lowest and highest degree, with at least `m` and at most `2 ^ ((1 - δ) n)` members. Then the mean squared error of the estimate is at most `K / m` times the product of the mean squares, where `K` depends on `δ` only. -/
public theorem error_extreme {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : ℕ → Ω → (Fin n → ZMod 2) → ℝ} {b : ℕ → ℝ},
    RandomFactors μ F b → (∀ i g x y, ∫ ω, F i ω (x + g) * F i ω (y + g) ∂μ = ∫ ω, F i ω x * F i ω y ∂μ) →
    (∀ i (σ : Equiv.Perm (Fin n)) x y, ∫ ω, F i ω (x ∘ σ) * F i ω (y ∘ σ) ∂μ = ∫ ω, F i ω x * F i ω y ∂μ) →
    ∀ (k : ℕ) (C : ℕ → Finset (Fin n → ZMod 2)) {m : ℕ}, 0 < m → (∀ i < k, Extreme (C i) ∧ m ≤ #(C i) ∧ (#(C i) : ℝ) ≤ 2 ^ ((1 - δ) * n)) →
      ∫ ω, (mean (∏ i ∈ range k, F i ω) - coefficients (fun i => parityCoefficient (F i ω)) C k 0) ^ 2 ∂μ ≤ K / m * ∏ i ∈ range k, b i := by
  obtain ⟨K, K0, hK⟩ := card_le_of_extreme hδ
  refine ⟨K, K0, fun n Ω _ μ _ F b h shift perm k C m m0 hC => ?_⟩
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have N0 : 0 < ⌈(m : ℝ) / K⌉₊ := Nat.ceil_pos.2 (by positivity)
  refine (error_degrees h shift perm k C N0 fun i hi S hS => Nat.ceil_le.2 ?_).trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => h.nonneg i))
  · obtain ⟨h1, h2, h3⟩ := hC i hi
    rw [div_le_iff₀ K0, mul_comm]
    exact le_trans (by exact_mod_cast h2) (hK n (C i) h1 h3 S hS)
  · rw [show K / m = 1 / (m / K) from (one_div_div _ _).symm]
    exact one_div_le_one_div_of_le (by positivity) (Nat.le_ceil _)

end AISafetyAtlas.Learning.ExtremeDegrees

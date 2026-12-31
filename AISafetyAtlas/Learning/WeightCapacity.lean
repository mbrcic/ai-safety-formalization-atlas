module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How much a model of a given size can hold

A model is trained on random facts or texts and must give them back. Its state after training is one of `|W|`, so it holds `log |W|` nats. The *address* of a text is minus the logarithm of the chance
that the model gives it. How short can addresses get, and what happens when the memory is full?

* `card_short_le` -- **few texts have a short address, also after training.** At most `|W| * exp b` texts get an address of at most `b`. With one state this is the count for a fixed model.
* `entropy_sub_le` -- **after the limit, each bit costs one bit.** For any source, the average address is at least the entropy of the source minus `log |W|`.
* `saving_le` -- the same on every set of facts together: what training saves on some facts it cannot save on others.
* `memory_price_le`, `price_attained` -- **memory has a price.** Facts are used with the frequencies `f`. For every `t ≥ 0` the average address in use is at least `∑ min (f i) t * log |V i| - t * log |W|`. Storing
  what is used most attains this when a whole number of facts fits. The best `t` is the frequency at which facts stop being stored.
* `answered_le` -- **honest or complete, not both.** A model that may say "I do not know" answers at least `m` questions with at most `e` mistakes only for a small share of all tables of facts, once `m` is more
  than what fits. With `s = 0` and `e = 0`, each answer beyond the memory divides that share by the number of possible values.
* `card_le_of_robust`, `exists_robust` -- **capacity is linear in the number of weights and logarithmic in their precision.** Weights in `[-A, A]` that may each move by `δ` hold at most `(⌊A / δ⌋ + 1) ^ |P|`
  contents, and with gaps a little above `2 * δ` that many fit. `saving_le_of_precision` is the same for addresses instead of exact contents.
* `one_weight_suffices` -- without a limit on precision and on how a weight is read, one weight holds every infinite sequence of bits.

## Scope

* The facts are independent and all values are equally likely. A text that a model can already predict, or can compute, has less to store: what counts is its entropy and not its length.
* The bounds hold for every way of training and every kind of model. They say what is possible at best. A real training run can store less, and can keep other facts than those used most.
* `answered_le` is about the share of the tables of facts, not about one given table.
* `one_weight_suffices` has no computing model. Networks of fixed depth that add, multiply and compare read much less from a weight: with `W` real weights and `L` layers of piecewise linear units the VC dimension
  is at most of order `W * L * log W` (Bartlett and others, 2019). That bound is not proved here.

## Provenance

The counting bound and the bound by entropy are standard; Z. Allen-Zhu and Y. Li, *Physics of language models: part 3.3* (ICLR 2025; arXiv:2404.05405), Theorem 3.2, state one for a model that stores facts. The average number of
mistakes at a given memory is the rate-distortion function (Shannon, 1959), used for facts by X. Wang, S. Xu and R. Guo (arXiv:2609.12111), Theorem 3.1; `answered_le` bounds the share of tables instead, and allows
abstention. The count of contents by weights times precision is Theorem 6.1 of G. Vardi, G. Yehudai and O. Shamir (arXiv:2110.03187), there for weights of `B` bits. That skills are learned in the order of use is
assumed by E. Michaud and others (arXiv:2303.13506); in `memory_price_le` it is what the best model does.
-/

namespace AISafetyAtlas.Learning.WeightCapacity

open Finset

variable {W : Type*} [Fintype W]

/-! ### One text -/

/-- The chances that the trained states give to the right texts add up to at most the number of states. -/
public theorem trained_le {X : Type*} [Fintype X] (q : W → X → ℝ) (h0 : ∀ w x, 0 ≤ q w x)
    (h1 : ∀ w, ∑ x, q w x ≤ 1) (train : X → W) :
    ∑ x, q (train x) x ≤ Fintype.card W := by
  calc ∑ x, q (train x) x ≤ ∑ x, ∑ w, q w x :=
        sum_le_sum fun x _ => single_le_sum (f := fun w => q w x) (fun w _ => h0 w x) (mem_univ _)
    _ = ∑ w, ∑ x, q w x := sum_comm
    _ ≤ ∑ _w : W, (1 : ℝ) := sum_le_sum fun w _ => h1 w
    _ = _ := by simp

/-- **Few texts have a short address, also after training.** At most `|W| * exp b` texts get an address of at most `b`, however the state is chosen for each text.
One state is the case of a fixed model. -/
public theorem card_short_le {X : Type*} [Fintype X] (q : W → X → ℝ) (h0 : ∀ w x, 0 ≤ q w x)
    (h1 : ∀ w, ∑ x, q w x ≤ 1) (train : X → W) (b : ℝ) :
    (#{x | Real.exp (-b) ≤ q (train x) x} : ℝ) ≤ Fintype.card W * Real.exp b := by
  have h : (#{x | Real.exp (-b) ≤ q (train x) x} : ℝ) * Real.exp (-b) ≤ Fintype.card W := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun x => q (train x) x) _ fun x hx => (mem_filter.1 hx).2).trans ?_
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => h0 _ _).trans
      (trained_le q h0 h1 train)
  have := mul_le_mul_of_nonneg_right h (Real.exp_pos b).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this

/-- Any source `p`: average address after training is at least entropy minus log of the number of states. -/
public theorem entropy_sub_le {X : Type*} [Fintype X] [Nonempty W] (p : X → ℝ) (hp : ∀ x, 0 < p x)
    (hp1 : ∑ x, p x = 1) (q : W → X → ℝ) (h0 : ∀ w x, 0 ≤ q w x)
    (h1 : ∀ w, ∑ x, q w x ≤ 1) (train : X → W) (pos : ∀ x, 0 < q (train x) x) :
    ∑ x, p x * (-Real.log (p x)) - Real.log (Fintype.card W)
      ≤ ∑ x, p x * (-Real.log (q (train x) x)) := by
  have hM : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have key : ∀ x, p x * (Real.log (q (train x) x) - Real.log (p x) - Real.log (Fintype.card W))
      ≤ q (train x) x / Fintype.card W - p x := fun x => by
    have hx := hp x
    have := Real.log_le_sub_one_of_pos (div_pos (pos x) (mul_pos hx hM))
    rw [Real.log_div (pos x).ne' (mul_pos hx hM).ne', Real.log_mul hx.ne' hM.ne'] at this
    calc _ = p x * (Real.log (q (train x) x) - (Real.log (p x) + Real.log (Fintype.card W))) := by ring
      _ ≤ p x * (q (train x) x / (p x * Fintype.card W) - 1) := mul_le_mul_of_nonneg_left this hx.le
      _ = _ := by field_simp
  have s := sum_le_sum fun x (_ : x ∈ (univ : Finset X)) => key x
  rw [sum_sub_distrib, hp1, ← sum_div] at s
  have : (∑ x, q (train x) x) / Fintype.card W ≤ 1 := (div_le_one hM).2 (trained_le q h0 h1 train)
  have e : ∑ x, p x * (Real.log (q (train x) x) - Real.log (p x) - Real.log (Fintype.card W))
      = ∑ x, p x * (-Real.log (p x)) - ∑ x, p x * (-Real.log (q (train x) x))
        - Real.log (Fintype.card W) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, mul_neg, sum_neg_distrib]; ring
  linarith

/-! ### Many facts -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]
  [∀ i, Nonempty (V i)]

/-- The average address of fact `i` after training, over all tables of facts. The state `train x` gives the value `v` of fact `i` the chance `q (train x) i v`. -/
@[expose] public noncomputable def loss {Θ : Type*} (q : Θ → ∀ i, V i → ℝ) (train : (∀ i, V i) → Θ) (i : ι) : ℝ :=
  (∑ x : ∀ i, V i, -Real.log (q (train x) i (x i))) / Fintype.card (∀ i, V i)

/-- On every set of facts together, training saves at most the log of the number of states. -/
public theorem saving_le [Nonempty W] (q : W → ∀ i, V i → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v)
    (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (∀ i, V i) → W)
    (pos : ∀ x i, 0 < q (train x) i (x i)) (S : Finset ι) :
    ∑ i ∈ S, (Real.log (Fintype.card (V i)) - loss q train i) ≤ Real.log (Fintype.card W) := by
  classical
  have hM : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card (∀ i, V i) := by exact_mod_cast Fintype.card_pos
  have hV : ∀ i, (0 : ℝ) < Fintype.card (V i) := fun i => by exact_mod_cast Fintype.card_pos
  let g : W → ∀ i, V i → ℝ := fun w i v => if i ∈ S then q w i v * Fintype.card (V i) else 1
  have g0 : ∀ w i v, 0 ≤ g w i v := fun w i v => by
    by_cases h : i ∈ S <;> simp [g, h, mul_nonneg (h0 w i v) (hV i).le]
  have one : ∀ w, ∑ x : ∀ i, V i, ∏ i, g w i (x i) ≤ Fintype.card (∀ i, V i) := fun w => by
    have : ∑ x : ∀ i, V i, ∏ i, g w i (x i) = ∏ i, ∑ v, g w i v := by
      rw [prod_univ_sum, Fintype.piFinset_univ]
    rw [this, Fintype.card_pi, Nat.cast_prod]
    refine prod_le_prod (fun i _ => sum_nonneg fun v _ => g0 w i v) fun i _ => ?_
    by_cases h : i ∈ S
    · simp only [g, h, if_true, ← sum_mul]
      nlinarith [h1 w i, hV i]
    · simp [g, h]
  have all : ∑ x : ∀ i, V i, ∏ i, g (train x) i (x i) ≤ Fintype.card W * Fintype.card (∀ i, V i) := by
    calc _ ≤ ∑ x : ∀ i, V i, ∑ w, ∏ i, g w i (x i) :=
          sum_le_sum fun x _ => single_le_sum (f := fun w => ∏ i, g w i (x i))
            (fun w _ => prod_nonneg fun i _ => g0 w i _) (mem_univ _)
      _ = ∑ w, ∑ x : ∀ i, V i, ∏ i, g w i (x i) := sum_comm
      _ ≤ ∑ _w : W, (Fintype.card (∀ i, V i) : ℝ) := sum_le_sum fun w _ => one w
      _ = _ := by simp
  have point : ∀ x : ∀ i, V i,
      ∑ i ∈ S, (Real.log (Fintype.card (V i)) + Real.log (q (train x) i (x i)))
        ≤ (∏ i, g (train x) i (x i)) / Fintype.card W - 1 + Real.log (Fintype.card W) := fun x => by
    have gp : ∀ i, 0 < g (train x) i (x i) := fun i => by
      by_cases h : i ∈ S <;> simp [g, h, mul_pos (pos x i) (hV i)]
    have e : ∑ i ∈ S, (Real.log (Fintype.card (V i)) + Real.log (q (train x) i (x i)))
        = Real.log (∏ i, g (train x) i (x i)) := by
      rw [Real.log_prod (fun i _ => (gp i).ne'), ← sum_filter_add_sum_filter_not univ (· ∈ S)]
      rw [sum_eq_zero (s := univ.filter (· ∉ S)) fun i hi => by simp [g, (mem_filter.1 hi).2],
        add_zero]
      simp only [filter_mem_eq_inter, univ_inter]
      refine sum_congr rfl fun i hi => ?_
      simp only [g, hi, if_true]
      rw [Real.log_mul (pos x i).ne' (hV i).ne', add_comm]
    have := Real.log_le_sub_one_of_pos (div_pos (prod_pos fun i (_ : i ∈ univ) => gp i) hM)
    rw [Real.log_div (prod_pos fun i (_ : i ∈ univ) => gp i).ne' hM.ne'] at this
    rw [e]; linarith
  have s := sum_le_sum fun x (_ : x ∈ (univ : Finset (∀ i, V i))) => point x
  have lhs : ∑ i ∈ S, (Real.log (Fintype.card (V i)) - loss q train i)
      = (∑ x : ∀ i, V i, ∑ i ∈ S,
          (Real.log (Fintype.card (V i)) + Real.log (q (train x) i (x i))))
          / Fintype.card (∀ i, V i) := by
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [loss, sum_add_distrib, sum_neg_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  rw [lhs, div_le_iff₀ hN]
  refine s.trans ?_
  rw [sum_add_distrib, sum_sub_distrib, ← sum_div]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  have : (∑ x : ∀ i, V i, ∏ i, g (train x) i (x i)) / Fintype.card W
      ≤ Fintype.card (∀ i, V i) := by rw [div_le_iff₀ hM]; linarith
  linarith

/-- **The price of memory.** Facts used with weights `f`; for every price `t`, the average address
in use is at least `∑ min (f i) t * log |V i| - t * log |W|`. -/
public theorem memory_price_le [Nonempty W] (q : W → ∀ i, V i → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v)
    (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (∀ i, V i) → W)
    (pos : ∀ x i, 0 < q (train x) i (x i)) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, min (f i) t * Real.log (Fintype.card (V i)) - t * Real.log (Fintype.card W)
      ≤ ∑ i, f i * loss q train i := by
  classical
  let s : ι → ℝ := fun i => Real.log (Fintype.card (V i)) - loss q train i
  let S := univ.filter fun i => 0 < s i
  have hq1 : ∀ x i, q (train x) i (x i) ≤ 1 := fun x i =>
    (single_le_sum (f := fun v => q (train x) i v) (fun v _ => h0 _ i v) (mem_univ _)).trans (h1 _ i)
  have l0 : ∀ i, 0 ≤ loss q train i := fun i => div_nonneg
    (sum_nonneg fun x _ => neg_nonneg.2 (Real.log_nonpos (pos x i).le (hq1 x i))) (Nat.cast_nonneg _)
  have cap : t * ∑ i ∈ S, s i ≤ t * Real.log (Fintype.card W) :=
    mul_le_mul_of_nonneg_left (saving_le q h0 h1 train pos S) ht
  have split : ∀ i, f i * s i ≤ (if 0 < s i then t * s i else 0)
      + (f i - min (f i) t) * Real.log (Fintype.card (V i)) := fun i => by
    have a : s i ≤ Real.log (Fintype.card (V i)) := by simp only [s]; linarith [l0 i]
    have b : 0 ≤ Real.log (Fintype.card (V i)) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    split_ifs with h
    · rcases le_total (f i) t with g | g
      · rw [min_eq_left g]; nlinarith
      · rw [min_eq_right g]; nlinarith
    · have : 0 ≤ (f i - min (f i) t) := sub_nonneg.2 (min_le_left _ _)
      have := mul_nonneg this b
      nlinarith [hf i, not_lt.1 h, mul_nonneg (hf i) (neg_nonneg.2 (not_lt.1 h))]
  have tot := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => split i
  rw [sum_add_distrib, ← sum_filter, ← mul_sum] at tot
  simp only [s, mul_sub, sub_mul, sum_sub_distrib] at tot cap
  simp only [S, s] at cap
  linarith

/-- **The price is reached.** If the memory holds exactly the facts of `S`, all used at least as often as `t` and all others at most as often, then
storing `S` and guessing the rest attains the bound of `memory_price_le`. -/
public theorem price_attained (S : Finset ι) (f : ι → ℝ) {t : ℝ} (hS : ∀ i ∈ S, t ≤ f i) (hn : ∀ i ∉ S, f i ≤ t) :
    ∃ (q : (∀ i : S, V i) → ∀ i, V i → ℝ) (train : (∀ i, V i) → ∀ i : S, V i),
      (∀ w i v, 0 ≤ q w i v) ∧ (∀ w i, ∑ v, q w i v ≤ 1) ∧ (∀ x i, 0 < q (train x) i (x i)) ∧
      ∑ i, f i * loss q train i = ∑ i, min (f i) t * Real.log (Fintype.card (V i)) - t * Real.log (Fintype.card (∀ i : S, V i)) := by
  classical
  have hV : ∀ i, (0 : ℝ) < Fintype.card (V i) := fun i => by exact_mod_cast Fintype.card_pos
  have hN : (Fintype.card (∀ i, V i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let q : (∀ i : S, V i) → ∀ i, V i → ℝ := fun w i v =>
    if h : i ∈ S then (if v = w ⟨i, h⟩ then 1 else 0) else (Fintype.card (V i) : ℝ)⁻¹
  let train : (∀ i, V i) → ∀ i : S, V i := fun x i => x i
  have at_ : ∀ x i, q (train x) i (x i) = if i ∈ S then 1 else (Fintype.card (V i) : ℝ)⁻¹ := fun x i => by
    by_cases h : i ∈ S <;> simp [q, train, h]
  have l : ∀ i, loss q train i = if i ∈ S then 0 else Real.log (Fintype.card (V i)) := fun i => by
    by_cases h : i ∈ S
    · simp [loss, at_, h]
    · simp only [loss, at_, h, if_false, Real.log_inv, neg_neg, sum_const, card_univ, nsmul_eq_mul]
      field_simp
  refine ⟨q, train, fun w i v => ?_, fun w i => ?_, fun x i => ?_, ?_⟩
  · by_cases h : i ∈ S
    · simp only [q, h, dif_pos]; split_ifs <;> norm_num
    · simp only [q, h, dif_neg, not_false_iff]; exact (inv_pos.2 (hV i)).le
  · by_cases h : i ∈ S
    · simp [q, h]
    · simp [q, h, (hV i).ne']
  · rw [at_]; split_ifs
    · exact one_pos
    · exact inv_pos.2 (hV i)
  · have cardS : Real.log (Fintype.card (∀ i : S, V i)) = ∑ i, if i ∈ S then Real.log (Fintype.card (V i)) else 0 := by
      rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (s := univ) (f := fun i : S => (Fintype.card (V i) : ℝ)) fun i _ => (hV i).ne', sum_ite_mem, univ_inter,
        ← sum_coe_sort S fun i => Real.log (Fintype.card (V i))]
    rw [cardS, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [l]
    by_cases h : i ∈ S
    · simp [h, min_eq_right (hS i h)]
    · simp [h, min_eq_left (hn i h)]

/-- **Honest or complete, not both.** At most `|W| (1+(v-1)s)^m v^(K-m) / s^e` of the tables let some
trained state answer at least `m` of `K` questions with at most `e` wrong answers. -/
public theorem answered_le {K v : ℕ} (hv : 1 ≤ v) (a : W → Fin K → Option (Fin v))
    {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (m e : ℕ) (train : (Fin K → Fin v) → W) :
    ((univ.filter fun x : Fin K → Fin v =>
        m ≤ #(univ.filter fun i => a (train x) i ≠ none) ∧
        #(univ.filter fun i => a (train x) i ≠ none ∧ a (train x) i ≠ some (x i)) ≤ e).card : ℝ) * s ^ e
      ≤ Fintype.card W * ((1 + (v - 1) * s) ^ m * (v : ℝ) ^ (K - m)) := by
  classical
  have v1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  let g : W → Fin K → Fin v → ℝ := fun w i y => if a w i ≠ none ∧ a w i ≠ some y then s else 1
  have g0 : ∀ w i y, 0 ≤ g w i y := fun w i y => by simp only [g]; split_ifs <;> linarith
  have pw : ∀ w (x : Fin K → Fin v), ∏ i, g w i (x i)
      = s ^ #(univ.filter fun i => a w i ≠ none ∧ a w i ≠ some (x i)) := fun w x => by
    simp only [g]; rw [prod_ite]; simp
  have rowS : ∀ w i, ∑ y, g w i y = if a w i ≠ none then 1 + (v - 1) * s else (v : ℝ) := fun w i => by
    cases h : a w i with
    | none => simp [g, h]
    | some z =>
      have : ∀ y, g w i y = s + if y = z then 1 - s else 0 := fun y => by
        by_cases hy : y = z
        · simp [g, h, hy]
        · have : z ≠ y := fun c => hy c.symm
          simp [g, h, hy, this]
      simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      simp; ring
  have c0 : (0 : ℝ) ≤ 1 + (v - 1) * s := by nlinarith
  have cv : 1 + ((v : ℝ) - 1) * s ≤ v := by nlinarith
  have tot : ∀ w, m ≤ #(univ.filter fun i => a w i ≠ none) →
      ∑ x : Fin K → Fin v, ∏ i, g w i (x i) ≤ (1 + (v - 1) * s) ^ m * (v : ℝ) ^ (K - m) := fun w hw => by
    have e1 : ∑ x : Fin K → Fin v, ∏ i, g w i (x i) = ∏ i, ∑ y, g w i y := by
      rw [prod_univ_sum, Fintype.piFinset_univ]
    rw [e1]; simp only [rowS]; rw [prod_ite, prod_const, prod_const]
    have cnt := card_filter_add_card_filter_not (s := (univ : Finset (Fin K))) (fun i => a w i ≠ none)
    rw [card_univ, Fintype.card_fin] at cnt
    set n := #(univ.filter fun i => a w i ≠ none)
    set r := #(univ.filter fun i => ¬ a w i ≠ none)
    have : K - m = (n - m) + r := by omega
    rw [this, pow_add, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (1 + ((v : ℝ) - 1) * s) ^ n = (1 + (v - 1) * s) ^ m * (1 + (v - 1) * s) ^ (n - m) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c0 cv _) (pow_nonneg c0 _)
  rw [← nsmul_eq_mul, ← sum_const]
  set B := (1 + ((v : ℝ) - 1) * s) ^ m * (v : ℝ) ^ (K - m)
  calc _ ≤ ∑ x ∈ univ.filter fun x : Fin K → Fin v =>
            m ≤ #(univ.filter fun i => a (train x) i ≠ none) ∧
            #(univ.filter fun i => a (train x) i ≠ none ∧ a (train x) i ≠ some (x i)) ≤ e,
          ∑ w ∈ univ.filter (fun w => m ≤ #(univ.filter fun i => a w i ≠ none)), ∏ i, g w i (x i) := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
        refine le_trans ?_ (single_le_sum (f := fun w => ∏ i, g w i (x i))
          (fun w _ => prod_nonneg fun i _ => g0 w i _) (mem_filter.2 ⟨mem_univ (train x), h1⟩))
        simp only [pw]
        exact pow_le_pow_of_le_one s0 s1 h2
    _ ≤ ∑ x : Fin K → Fin v, ∑ w ∈ univ.filter (fun w => m ≤ #(univ.filter fun i => a w i ≠ none)),
          ∏ i, g w i (x i) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
          sum_nonneg fun w _ => prod_nonneg fun i _ => g0 w i _
    _ = ∑ w ∈ univ.filter (fun w => m ≤ #(univ.filter fun i => a w i ≠ none)),
          ∑ x : Fin K → Fin v, ∏ i, g w i (x i) := sum_comm
    _ ≤ ∑ w ∈ univ.filter (fun w => m ≤ #(univ.filter fun i => a w i ≠ none)), B :=
        sum_le_sum fun w hw => tot w (mem_filter.1 hw).2
    _ ≤ Fintype.card W * B := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) (by positivity)

/-! ### Precision -/

/-- Weights in `[-A, A]` lie within `δ` of one of `⌊A / δ⌋ + 1` midpoints each. -/
private theorem exists_cell {P : Type*} {A δ : ℝ} (hδ : 0 < δ) {w : P → ℝ} (range : ∀ p, |w p| ≤ A) :
    ∃ j : P → Fin (⌊A / δ⌋₊ + 1), ∀ p, |((2 * (j p : ℕ) + 1) * δ - A) - w p| ≤ δ := by
  refine ⟨fun p => ⟨⌊(w p + A) / (2 * δ)⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor ?_)⟩, fun p => ?_⟩
  · rw [div_le_div_iff₀ (by positivity) hδ]
    nlinarith [(abs_le.1 (range p)).2]
  · have l := Nat.floor_le (div_nonneg (by linarith [(abs_le.1 (range p)).1]) (by positivity) : 0 ≤ (w p + A) / (2 * δ))
    have r := Nat.lt_floor_add_one ((w p + A) / (2 * δ))
    rw [le_div_iff₀ (by positivity)] at l
    rw [div_lt_iff₀ (by positivity)] at r
    rw [abs_le]; constructor <;> simp only <;> nlinarith

/-- **Capacity is linear in the number of weights and logarithmic in their precision.** Weights in `[-A, A]` from which the content `t` can still be read after each
weight moves by at most `δ` hold at most `(⌊A / δ⌋ + 1) ^ |P|` different contents. -/
public theorem card_le_of_robust {P T : Type*} [Fintype P] [Fintype T] {A δ : ℝ} (hδ : 0 < δ)
    (read : (P → ℝ) → T) (write : T → P → ℝ) (range : ∀ t p, |write t p| ≤ A)
    (robust : ∀ t w, (∀ p, |w p - write t p| ≤ δ) → read w = t) :
    Fintype.card T ≤ (⌊A / δ⌋₊ + 1) ^ Fintype.card P := by
  classical
  choose cell near using fun t => exists_cell hδ (range t)
  have := Fintype.card_le_of_injective cell fun s t h => by
    rw [← robust s _ (near s), ← robust t _ (near t), h]
  simpa [Fintype.card_fun] using this

/-- **That many can be stored.** If `m` values with gaps `s > 2 * δ` fit in `[-A, A]`, then `m ^ |P|` contents can be written so that they survive every change of at
most `δ` in each weight. -/
public theorem exists_robust {P T : Type*} [Fintype P] [Fintype T] [Nonempty T] {A δ s : ℝ}
    (hδ : 0 ≤ δ) (hs : 2 * δ < s) {m : ℕ} (hm : ((m : ℝ) - 1) * s ≤ 2 * A)
    (hT : Fintype.card T ≤ m ^ Fintype.card P) :
    ∃ (read : (P → ℝ) → T) (write : T → P → ℝ), (∀ t p, |write t p| ≤ A) ∧
      ∀ t w, (∀ p, |w p - write t p| ≤ δ) → read w = t := by
  classical
  have : Fintype.card T ≤ Fintype.card (P → Fin m) := by simpa [Fintype.card_fun] using hT
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le this
  let write : T → P → ℝ := fun t p => -A + (f t p : ℕ) * s
  have s0 : 0 < s := by linarith
  have key : ∀ (t u : T) (w : P → ℝ), (∀ p, |w p - write t p| ≤ δ) → (∀ p, |w p - write u p| ≤ δ) → t = u :=
    fun t u w ht hu => f.injective <| funext fun p => Fin.ext <| by
      have a := abs_le.1 (ht p); have b := abs_le.1 (hu p)
      simp only [write] at a b
      by_contra ne
      rcases Nat.lt_or_gt_of_ne ne with h | h
      · have : ((f t p : ℕ) : ℝ) + 1 ≤ (f u p : ℕ) := by exact_mod_cast h
        nlinarith
      · have : ((f u p : ℕ) : ℝ) + 1 ≤ (f t p : ℕ) := by exact_mod_cast h
        nlinarith
  refine ⟨fun w => if h : ∃ t, ∀ p, |w p - write t p| ≤ δ then h.choose else Classical.arbitrary T,
    write, fun t p => ?_, fun t w ht => ?_⟩
  · have : ((f t p : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (f t p).2
    have p0 : (0 : ℝ) ≤ (f t p : ℕ) := Nat.cast_nonneg _
    simp only [write]
    rw [abs_le]; constructor <;> nlinarith
  · have h : ∃ t, ∀ p, |w p - write t p| ≤ δ := ⟨t, ht⟩
    simp only [h, dif_pos]
    exact key _ _ w h.choose_spec ht

/-- **The price of rounding.** If moving each weight by at most `δ` raises no address by more than `η`, training saves on every set of facts at most
`|P| * log (⌊A / δ⌋ + 1)`, plus `η` for each fact. The weights are real numbers, so nothing is rounded in the model itself. -/
public theorem saving_le_of_precision {P : Type*} [Fintype P] {A δ η : ℝ} (hδ : 0 < δ) (q : (P → ℝ) → ∀ i, V i → ℝ)
    (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (∀ i, V i) → P → ℝ) (range : ∀ x p, |train x p| ≤ A)
    (stable : ∀ x w, (∀ p, |w p - train x p| ≤ δ) → ∀ i, 0 < q w i (x i) ∧ -Real.log (q w i (x i)) ≤ -Real.log (q (train x) i (x i)) + η)
    (S : Finset ι) :
    ∑ i ∈ S, (Real.log (Fintype.card (V i)) - loss q train i) ≤ Fintype.card P * Real.log (⌊A / δ⌋₊ + 1) + #S * η := by
  classical
  have hN : (0 : ℝ) < Fintype.card (∀ i, V i) := by exact_mod_cast Fintype.card_pos
  choose cell near using fun x => exists_cell hδ (range x)
  let mid : (P → Fin (⌊A / δ⌋₊ + 1)) → P → ℝ := fun j p => (2 * (j p : ℕ) + 1) * δ - A
  have main := saving_le (fun j => q (mid j)) (fun j => h0 (mid j)) (fun j => h1 (mid j)) cell
    (fun x i => (stable x _ (near x) i).1) S
  have up : ∀ i, loss (fun j => q (mid j)) cell i ≤ loss q train i + η := fun i => by
    simp only [loss]
    rw [div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
    refine (sum_le_sum fun x _ => (stable x _ (near x) i).2).trans ?_
    simp [sum_add_distrib, mul_comm]
  have cardW : Real.log (Fintype.card (P → Fin (⌊A / δ⌋₊ + 1))) = Fintype.card P * Real.log (⌊A / δ⌋₊ + 1) := by
    simp [Real.log_pow]
  rw [cardW] at main
  have := sum_le_sum fun i (_ : i ∈ S) => sub_le_sub_left (up i) (Real.log (Fintype.card (V i)))
  simp only [← sub_sub, sum_sub_distrib, sum_const, nsmul_eq_mul] at this main ⊢
  linarith

/-- **Without a limit on precision or on reading, one weight holds everything.** Some rule reads every infinite sequence of bits from one real number in `[0, 1]`. -/
public theorem one_weight_suffices : ∃ read : ℝ → ℕ → Bool, ∀ t : ℕ → Bool, ∃ w ∈ Set.Icc (0 : ℝ) 1, read w = t := by
  have : Cardinal.mk (ℕ → Bool) = Cardinal.mk (Set.Icc (0 : ℝ) 1) := by
    rw [Cardinal.mk_Icc_real (by norm_num)]; simp
  obtain ⟨e⟩ := Cardinal.eq.1 this
  refine ⟨fun w => if h : w ∈ Set.Icc (0 : ℝ) 1 then e.symm ⟨w, h⟩ else fun _ => false, fun t =>
    ⟨e t, (e t).2, by simp⟩⟩

end AISafetyAtlas.Learning.WeightCapacity

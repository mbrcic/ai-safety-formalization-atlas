module

public import AISafetyAtlas.Learning.MemoryPrice

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rules that serve many texts

`AISafetyAtlas.Learning.WeightCapacity` and `MemoryPrice` are about independent facts. Here texts can depend on each other, for example because they follow the same rule.

**One rule for each text.**

* `shared_price_le`, `shared_attained` -- **a rule is priced by the use of all its texts together.** So the best model can store a rule whose texts are rare one by one, and drop a fact that is used more than each of them. `shared_price_le` is the special case
  of `SharedRuleCapacity.shared_rule_price_le` in which each task needs the single rule `ρ a`.

**Any dependence.** The texts have any joint law `P`.

* `jointEntropy_sub_le` -- **what texts share is stored once.** The loss on a set of texts is at least what they hold together, `jointEntropy`, less the memory. This covers hierarchies and correlations of every kind.
* `levels_le` -- the price law: sort the texts by use, and count each level of use with what its texts hold together, less the memory.
* `shared_power_le` -- **shared rules change the exponent.** If use falls like `i ^ (-α)` and the first `m` texts hold about `m ^ β` nats together, the loss falls at best like `k ^ (1 - α / β)` in the memory `k`, for `α > β`. For independent facts `β = 1`, which is the exponent of `ScalingLimits`.
* `made_isLaw`, `jointEntropy_made` -- texts made by rules hold together exactly what their rules hold.

## Scope

* Except for `shared_attained` these are lower bounds. That a model can use what the texts share, by computing a text from several rules, is not shown; with rules that need each other, choosing the best rules is a harder problem than sorting by use.
* The limit is on memory. For too few examples the exponent with shared rules is not proved here.
* `P` is the law of the texts over the worlds that the model could have been trained in.

## Provenance

The bound is the counting argument for a source with memory, and the difference between the sum of the single entropies and the joint one is the total correlation of S. Watanabe (1960). Ł. Dębowski (JMLR 27, 2026; arXiv:2512.13491) uses the growth of the joint entropy of a text, Hilberg's
hypothesis, to derive scaling laws. G. Xu and others, *Learning rules, memorizing facts* (arXiv:2610.16233), Theorem 4.1, share a budget of information between one rule and single facts.
-/

namespace AISafetyAtlas.Learning.SharedRules

open Finset WeightCapacity MemoryPrice

/-! ### Texts that follow a rule -/

section OneRule

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {W : Type*} [Fintype W] [Nonempty W]

/-- The average address of the text `a`, which shows the value of the rule `ρ a`. -/
@[expose] public noncomputable def textLoss {Θ : Type*} (ρ : τ → ι) (q : Θ → ∀ a, V (ρ a) → ℝ) (train : (∀ i, V i) → Θ) (a : τ) : ℝ :=
  (∑ x : ∀ i, V i, -Real.log (q (train x) a (x (ρ a)))) / Fintype.card (∀ i, V i)

omit [Fintype ι] [DecidableEq ι] [Fintype τ] [∀ i, Nonempty (V i)] in
private theorem cast_sum {ρ : τ → ι} {i : ι} {a : τ} (h : ρ a = i) (F : V (ρ a) → ℝ) : ∑ v : V i, F (cast (congrArg V h.symm) v) = ∑ v, F v := by subst h; rfl

omit [Fintype ι] [DecidableEq ι] [Fintype τ] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
private theorem cast_at {ρ : τ → ι} {i : ι} {a : τ} (h : ρ a = i) (F : V (ρ a) → ℝ) (x : ∀ i, V i) : F (cast (congrArg V h.symm) (x i)) = F (x (ρ a)) := by subst h; rfl

/-- **A rule is priced by the use of all its texts together.** Every text `a` follows the rule `ρ a`, and every rule has a text. The bound is that of `memory_price_le`, with the use of a rule the sum of the uses of its texts. -/
public theorem shared_price_le (ρ : τ → ι) (onto : Function.Surjective ρ) (q : W → ∀ a, V (ρ a) → ℝ) (h0 : ∀ w a v, 0 ≤ q w a v) (h1 : ∀ w a, ∑ v, q w a v ≤ 1)
    (train : (∀ i, V i) → W) (pos : ∀ x a, 0 < q (train x) a (x (ρ a))) (f : τ → ℝ) (hf : ∀ a, 0 ≤ f a) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, min (∑ a with ρ a = i, f a) t * Real.log (Fintype.card (V i)) - t * Real.log (Fintype.card W) ≤ ∑ a, f a * textLoss ρ q train a := by
  classical
  -- for each rule, answer as for its best text
  have ne : ∀ i, (univ.filter fun a => ρ a = i).Nonempty := fun i => (onto i).imp fun a h => mem_filter.2 ⟨mem_univ _, h⟩
  choose b hb least using fun i => exists_min_image (univ.filter fun a => ρ a = i) (textLoss ρ q train) (ne i)
  have hb' : ∀ i, ρ (b i) = i := fun i => (mem_filter.1 (hb i)).2
  let r : W → ∀ i, V i → ℝ := fun w i v => q w (b i) (cast (congrArg V (hb' i).symm) v)
  have l : ∀ i, loss r train i = textLoss ρ q train (b i) := fun i => by
    simp only [loss, textLoss, r]
    congr 1
    exact sum_congr rfl fun x _ => by rw [cast_at (hb' i) (q (train x) (b i)) x]
  have p := memory_price_le r (fun w i v => h0 _ _ _) (fun w i => (cast_sum (hb' i) (q w (b i))).trans_le (h1 _ _)) train
    (fun x i => by simp only [r]; rw [cast_at (hb' i) (q (train x) (b i)) x]; exact pos _ _) (fun i => ∑ a with ρ a = i, f a) (fun i => sum_nonneg fun a _ => hf a) ht
  refine p.trans ?_
  rw [← sum_fiberwise univ ρ]
  refine sum_le_sum fun i _ => ?_
  rw [l, sum_mul]
  exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (least i a ha) (hf a)

/-- **Storing the rules with the most use in total is best.** With the memory for the rules of `S`, and a price between their total use and that of the others, the bound of `shared_price_le` is reached. -/
public theorem shared_attained (ρ : τ → ι) (S : Finset ι) (f : τ → ℝ) (hf : ∀ a, 0 ≤ f a) {t : ℝ} (ht : 0 ≤ t) (hS : ∀ i ∈ S, t ≤ ∑ a with ρ a = i, f a)
    (hn : ∀ i ∉ S, ∑ a with ρ a = i, f a ≤ t) :
    ∃ (q : Fin (∏ i ∈ S, Fintype.card (V i)) → ∀ a, V (ρ a) → ℝ) (train : (∀ i, V i) → Fin (∏ i ∈ S, Fintype.card (V i))),
      (∀ w a v, 0 ≤ q w a v) ∧ (∀ w a, ∑ v, q w a v ≤ 1) ∧ (∀ x a, 0 < q (train x) a (x (ρ a))) ∧
      ∑ a, f a * textLoss ρ q train a = ∑ i ∈ Sᶜ, (∑ a with ρ a = i, f a) * Real.log (Fintype.card (V i)) := by
  classical
  obtain ⟨q, train, h0, h1, pos, e⟩ := (isLeast_of_price (V := V) S (fun i => ∑ a with ρ a = i, f a) (fun i => sum_nonneg fun a _ => hf a) ht hS hn).1
  refine ⟨fun w a => q w (ρ a), train, fun w a => h0 w _, fun w a => h1 w _, fun x a => pos x _, ?_⟩
  rw [e, ← sum_fiberwise univ ρ]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun a ha => by rw [← (mem_filter.1 ha).2]; rfl

end OneRule

/-! ### Texts with any dependence -/

section Dependent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {W : Type*} [Fintype W] [Nonempty W]

/-- The chance of the values `u` of the texts of `S`, if all texts together have the law `P`. -/
@[expose] public def part (P : (∀ i, V i) → ℝ) (S : Finset ι) (u : ∀ i : S, V i) : ℝ := ∑ x with (fun i : S => x i) = u, P x

/-- The entropy of the texts of `S`, in nats: what they hold together, with everything shared counted once. -/
@[expose] public noncomputable def jointEntropy (P : (∀ i, V i) → ℝ) (S : Finset ι) : ℝ := ∑ x, P x * -Real.log (part P S fun i => x i)

/-- The mean address of text `i`. -/
@[expose] public noncomputable def meanLoss {Θ : Type*} (P : (∀ i, V i) → ℝ) (q : Θ → ∀ i, V i → ℝ) (train : (∀ i, V i) → Θ) (i : ι) : ℝ := ∑ x, P x * -Real.log (q (train x) i (x i))

/-- **What texts share is stored once.** For texts with any dependence, the loss on every set `S` of texts is at least the entropy of `S` less the memory. -/
public theorem jointEntropy_sub_le {P : (∀ i, V i) → ℝ} (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (q : W → ∀ i, V i → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v)
    (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (∀ i, V i) → W) (pos : ∀ x i, 0 < q (train x) i (x i)) (S : Finset ι) :
    jointEntropy P S - Real.log (Fintype.card W) ≤ ∑ i ∈ S, meanLoss P q train i := by
  classical
  have hM : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  let r : (∀ i, V i) → ∀ i : S, V i := fun x i => x i
  let g : W → (∀ i : S, V i) → ℝ := fun w u => ∏ i : S, q w i (u i)
  have g0 : ∀ w u, 0 ≤ g w u := fun w u => prod_nonneg fun i _ => h0 _ _ _
  have g1 : ∀ w, ∑ u, g w u ≤ 1 := fun w => by
    have : ∑ u : ∀ i : S, V i, g w u = ∏ i : S, ∑ v, q w i v := by rw [prod_univ_sum, Fintype.piFinset_univ]
    rw [this]; exact prod_le_one (fun i _ => sum_nonneg fun v _ => h0 _ _ _) fun i _ => h1 w i
  have m0 : ∀ u, 0 ≤ part P S u := fun u => sum_nonneg fun x _ => hP x
  have mp : ∀ x, P x ≤ part P S (r x) := fun x => single_le_sum (f := P) (fun y _ => hP y) (mem_filter.2 ⟨mem_univ _, rfl⟩)
  have one : ∀ w, ∑ x, P x * (g w (r x) / part P S (r x)) ≤ 1 := fun w => by
    rw [← sum_fiberwise univ r]
    refine (sum_le_sum fun u _ => ?_).trans (g1 w)
    have : ∑ x with r x = u, P x * (g w (r x) / part P S (r x)) = part P S u * (g w u / part P S u) := by
      have c : ∀ x ∈ univ.filter fun x => r x = u, P x * (g w (r x) / part P S (r x)) = P x * (g w u / part P S u) := fun x hx => by rw [(mem_filter.1 hx).2]
      rw [sum_congr rfl c, ← sum_mul]; rfl
    rw [this]
    rcases (m0 u).eq_or_lt with h | h
    · rw [← h, zero_mul]; exact g0 _ _
    · rw [mul_div_cancel₀ _ h.ne']
  have all : ∑ x, P x * (g (train x) (r x) / part P S (r x)) ≤ Fintype.card W := by
    calc _ ≤ ∑ x, ∑ w, P x * (g w (r x) / part P S (r x)) := sum_le_sum fun x _ =>
          single_le_sum (f := fun w => P x * (g w (r x) / part P S (r x))) (fun w _ => mul_nonneg (hP x) (div_nonneg (g0 _ _) (m0 _))) (mem_univ _)
      _ = ∑ w, ∑ x, P x * (g w (r x) / part P S (r x)) := sum_comm
      _ ≤ ∑ _w : W, 1 := sum_le_sum fun w _ => one w
      _ = _ := by simp
  have point : ∀ x, P x * (Real.log (g (train x) (r x)) - Real.log (part P S (r x)) - Real.log (Fintype.card W))
      ≤ P x * (g (train x) (r x) / part P S (r x)) / Fintype.card W - P x := fun x => by
    rcases (hP x).eq_or_lt with h | h
    · simp [← h]
    · have gp : 0 < g (train x) (r x) := prod_pos fun i _ => pos x i
      have pp := h.trans_le (mp x)
      have := Real.log_le_sub_one_of_pos (div_pos (div_pos gp pp) hM)
      rw [Real.log_div (div_pos gp pp).ne' hM.ne', Real.log_div gp.ne' pp.ne'] at this
      calc _ ≤ P x * (g (train x) (r x) / part P S (r x) / Fintype.card W - 1) := mul_le_mul_of_nonneg_left this h.le
        _ = _ := by ring
  have s := sum_le_sum fun x (_ : x ∈ univ) => point x
  rw [sum_sub_distrib, ← sum_div, hP1] at s
  have k : (∑ x, P x * (g (train x) (r x) / part P S (r x))) / Fintype.card W ≤ 1 := (div_le_one hM).2 all
  have e : ∑ i ∈ S, meanLoss P q train i = -∑ x, P x * Real.log (g (train x) (r x)) := by
    simp only [meanLoss, g, r]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [Real.log_prod fun (i : S) _ => (pos x i).ne', sum_coe_sort S fun i => Real.log (q (train x) i (x i)), ← mul_sum, sum_neg_distrib, mul_neg]
  have e2 : ∑ x, P x * (Real.log (g (train x) (r x)) - Real.log (part P S (r x)) - Real.log (Fintype.card W))
      = ∑ x, P x * Real.log (g (train x) (r x)) + jointEntropy P S - Real.log (Fintype.card W) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hP1, jointEntropy, mul_neg, sum_neg_distrib, r]; ring
  rw [e]; linarith

private theorem by_levels (f l : ℕ → ℝ) (K : ℕ) : ∑ i ∈ range K, f i * l i = ∑ j ∈ range K, (f j - f (j + 1)) * ∑ i ∈ range (j + 1), l i + f K * ∑ i ∈ range K, l i := by
  induction K with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ (fun j => (f j - f (j + 1)) * _), sum_range_succ l n]; ring

/-- **The price law for texts with any dependence.** The texts `0, ..., K - 1` are sorted by use. Each level counts with what its texts hold together, less the memory. -/
public theorem levels_le {K : ℕ} {V : Fin K → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {P : (∀ i, V i) → ℝ} (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (q : W → ∀ i, V i → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (∀ i, V i) → W) (pos : ∀ x i, 0 < q (train x) i (x i))
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (sorted : Antitone f) :
    ∑ j ∈ range K, (f j - f (j + 1)) * max (jointEntropy P {i | i.val ≤ j} - Real.log (Fintype.card W)) 0 ≤ ∑ i : Fin K, f i * meanLoss P q train i := by
  classical
  have l0 : ∀ i, 0 ≤ meanLoss P q train i := fun i => sum_nonneg fun x _ => mul_nonneg (hP x) (neg_nonneg.2 (Real.log_nonpos (pos x i).le
    ((single_le_sum (f := fun v => q (train x) i v) (fun v _ => h0 _ i v) (mem_univ _)).trans (h1 _ i))))
  let l : ℕ → ℝ := fun n => if h : n < K then meanLoss P q train ⟨n, h⟩ else 0
  have l0' : ∀ n, 0 ≤ l n := fun n => by simp only [l]; split_ifs; exacts [l0 _, le_rfl]
  have e : ∑ i : Fin K, f i * meanLoss P q train i = ∑ n ∈ range K, f n * l n := by
    rw [← Fin.sum_univ_eq_sum_range (fun n => f n * l n) K]
    exact sum_congr rfl fun i _ => by simp [l]
  rw [e, by_levels f l K]
  refine le_add_of_le_of_nonneg (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (max_le ?_ (sum_nonneg fun n _ => l0' n)) (sub_nonneg.2 (sorted (Nat.le_succ j)))) (mul_nonneg (hf K) (sum_nonneg fun n _ => l0' n))
  refine (jointEntropy_sub_le hP hP1 q h0 h1 train pos _).trans (le_of_eq ?_)
  have hj' : j + 1 ≤ K := mem_range.1 hj
  rw [sum_filter]
  have : ∀ i : Fin K, (if i.val ≤ j then meanLoss P q train i else 0) = (fun n => if n ≤ j then l n else 0) i.val := fun i => by simp [l]
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n ≤ j then l n else 0) K, ← sum_filter]
  exact sum_congr (by ext n; simp only [mem_filter, mem_range]; omega) fun _ _ => rfl

/-- **Shared rules change the exponent.** If use falls like `i ^ (-α)` and the first `m` texts hold at least `L * m ^ β` nats together, a memory of `k` nats loses at least of the order `k ^ (1 - α / β)`, as long as there are enough texts. For `α > β` this falls with `k`.
For independent texts `β = 1`. -/
public theorem shared_power_le {K : ℕ} {V : Fin K → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {P : (∀ i, V i) → ℝ} (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (q : W → ∀ i, V i → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (∀ i, V i) → W) (pos : ∀ x i, 0 < q (train x) i (x i))
    {c α β L : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) (hβ : 0 < β) (hL : 0 < L) (grow : ∀ j < K, L * ((j : ℝ) + 1) ^ β ≤ jointEntropy P {i | i.val ≤ j}) (hW : 1 < Fintype.card W) :
    Real.log (Fintype.card W) * (c * ((2 * Real.log (Fintype.card W) / L) ^ β⁻¹ + 1) ^ (-α) - c * ((K : ℝ) + 1) ^ (-α))
      ≤ ∑ i : Fin K, c * ((i.val : ℝ) + 1) ^ (-α) * meanLoss P q train i := by
  classical
  set k := Real.log (Fintype.card W) with hk
  have k0 : 0 < k := Real.log_pos (by exact_mod_cast hW)
  set y := (2 * k / L) ^ β⁻¹ with hy
  have y0 : 0 < y := by positivity
  have anti : ∀ a b : ℝ, 0 < a → a ≤ b → c * b ^ (-α) ≤ c * a ^ (-α) := fun a b ha h => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha h (by linarith)) hc
  let f : ℕ → ℝ := fun n => c * ((n : ℝ) + 1) ^ (-α)
  have f0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have fa : Antitone f := fun a b h => anti _ _ (by positivity) (by have : (a : ℝ) ≤ b := by exact_mod_cast h
                                                                    linarith)
  have main := levels_le hP hP1 q h0 h1 train pos f0 fa
  refine le_trans ?_ main
  have m1 : 1 ≤ ⌈y⌉₊ := Nat.one_le_ceil_iff.2 y0
  obtain ⟨j, hj⟩ : ∃ j, ⌈y⌉₊ = j + 1 := ⟨⌈y⌉₊ - 1, by omega⟩
  have jy : y ≤ (j : ℝ) + 1 := by have := Nat.le_ceil y; rw [hj] at this; exact_mod_cast this
  have jy' : (j : ℝ) + 1 ≤ y + 1 := by have := (Nat.ceil_lt_add_one y0.le).le; rw [hj] at this; exact_mod_cast this
  have term0 : ∀ i, 0 ≤ (f i - f (i + 1)) * max (jointEntropy P {i' : Fin K | i'.val ≤ i} - k) 0 := fun i => mul_nonneg (sub_nonneg.2 (fa (Nat.le_succ i))) (le_max_right _ _)
  by_cases h : j < K
  · have big : ∀ i ∈ Ico j K, (f i - f (i + 1)) * k ≤ (f i - f (i + 1)) * max (jointEntropy P {i' : Fin K | i'.val ≤ i} - k) 0 := fun i hi => by
      refine mul_le_mul_of_nonneg_left (le_max_of_le_left ?_) (sub_nonneg.2 (fa (Nat.le_succ i)))
      have : 2 * k / L ≤ ((i : ℝ) + 1) ^ β := by
        have a : y ≤ (i : ℝ) + 1 := by
          have : (j : ℝ) ≤ i := by exact_mod_cast (mem_Ico.1 hi).1
          linarith
        have := Real.rpow_le_rpow y0.le a hβ.le
        rwa [hy, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hβ.ne', Real.rpow_one] at this
      rw [div_le_iff₀ hL] at this
      have := grow i (mem_Ico.1 hi).2
      linarith
    have tel : ∑ i ∈ Ico j K, (f i - f (i + 1)) = f j - f K := by
      have := sum_Ico_sub f h.le
      rw [← neg_inj, ← sum_neg_distrib]; simp only [neg_sub]; exact this
    calc k * (c * (y + 1) ^ (-α) - c * ((K : ℝ) + 1) ^ (-α)) ≤ (f j - f K) * k := by
          have := anti _ _ (by positivity) jy'
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by simp only [f]; linarith) k0.le
      _ = ∑ i ∈ Ico j K, (f i - f (i + 1)) * k := by rw [← sum_mul, tel]
      _ ≤ _ := (sum_le_sum big).trans (sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (mem_Ico.1 hi).2) fun i _ _ => term0 i)
  · have : (K : ℝ) + 1 ≤ y + 1 := by
      have : (K : ℝ) ≤ j := by exact_mod_cast not_lt.1 h
      linarith [(Nat.ceil_lt_add_one y0.le), show ((⌈y⌉₊ : ℕ) : ℝ) = j + 1 by rw [hj]; push_cast; rfl]
    exact (mul_nonpos_of_nonneg_of_nonpos k0.le (by linarith [anti _ _ (by positivity) this])).trans (sum_nonneg fun i _ => term0 i)

end Dependent

/-! ### Texts made by rules -/

section Made

variable {ι κ B : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype B] [DecidableEq B] [Nonempty B]

/-- The law of texts that are made by rules: each rule has a value, all values are equally likely, and text `i` shows the value of the rule `ρ i`. -/
@[expose] public noncomputable def made (B : Type*) [Fintype B] [DecidableEq B] (ρ : ι → κ) (y : ι → B) : ℝ := #{x : κ → B | (fun i => x (ρ i)) = y} / Fintype.card (κ → B)

omit [Nonempty B] in
private theorem made_sum (ρ : ι → κ) (F : (ι → B) → ℝ) : ∑ y, made B ρ y * F y = (∑ x : κ → B, F fun i => x (ρ i)) / Fintype.card (κ → B) := by
  rw [← sum_fiberwise univ fun (x : κ → B) i => x (ρ i), sum_div]
  refine sum_congr rfl fun y _ => ?_
  have : ∀ x ∈ univ.filter fun x : κ → B => (fun i => x (ρ i)) = y, F (fun i => x (ρ i)) = F y := fun x hx => by rw [(mem_filter.1 hx).2]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, made]; ring

/-- `made` is a law. -/
public theorem made_isLaw (ρ : ι → κ) : (∀ y, 0 ≤ made B ρ y) ∧ ∑ y, made B ρ y = 1 := by
  refine ⟨fun y => by rw [made]; positivity, ?_⟩
  have h := made_sum (B := B) ρ fun _ => 1
  simp only [mul_one] at h
  rw [h, sum_const, card_univ, nsmul_eq_mul, mul_one, div_self (by exact_mod_cast Fintype.card_ne_zero)]

/-- **Texts made by rules hold together what their rules hold.** However many texts a set has, its entropy is the number of its rules times the size of one. -/
public theorem jointEntropy_made (ρ : ι → κ) (S : Finset ι) : jointEntropy (V := fun _ => B) (made B ρ) S = #(S.image ρ) * Real.log (Fintype.card B) := by
  have hB : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hX : (Fintype.card (κ → B) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have pt : ∀ x₀ : κ → B, part (V := fun _ => B) (made B ρ) S (fun i => x₀ (ρ i)) = ((Fintype.card B : ℝ) ^ #(S.image ρ))⁻¹ := fun x₀ => by
    have a : part (V := fun _ => B) (made B ρ) S (fun i => x₀ (ρ i)) = ∑ y : ι → B, made B ρ y * if (fun i : S => y i) = (fun i : S => x₀ (ρ i)) then 1 else 0 := by
      rw [part, sum_filter]; exact sum_congr rfl fun y _ => by split_ifs <;> simp
    rw [a, made_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have e : (univ.filter fun x : κ → B => (fun i : S => x (ρ i)) = fun i : S => x₀ (ρ i)) = Fintype.piFinset fun r => if r ∈ S.image ρ then {x₀ r} else univ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h r
        split_ifs with k
        · obtain ⟨i, hi, rfl⟩ := mem_image.1 k
          exact mem_singleton.2 (congrFun h ⟨i, hi⟩)
        · exact mem_univ _
      · intro h
        funext i
        have := h (ρ i)
        rwa [if_pos (mem_image_of_mem ρ i.2), mem_singleton] at this
    have c : #(Fintype.piFinset fun r => if r ∈ S.image ρ then {x₀ r} else (univ : Finset B)) * Fintype.card B ^ #(S.image ρ) = Fintype.card (κ → B) := by
      rw [Fintype.card_piFinset, Fintype.card_fun, ← prod_const, ← card_univ (α := κ), ← prod_const, ← prod_mul_prod_compl (S.image ρ) fun _ => Fintype.card B,
        ← prod_mul_prod_compl (S.image ρ) fun r => #(if r ∈ S.image ρ then {x₀ r} else (univ : Finset B)),
        prod_congr rfl fun r hr => by rw [if_pos hr, card_singleton], prod_const_one, one_mul, mul_comm]
      congr 1
      exact prod_congr rfl fun r hr => by rw [if_neg (mem_compl.1 hr), card_univ]
    have c' : (#(Fintype.piFinset fun r => if r ∈ S.image ρ then {x₀ r} else (univ : Finset B)) : ℝ) * (Fintype.card B : ℝ) ^ #(S.image ρ) = Fintype.card (κ → B) := by exact_mod_cast c
    rw [e, eq_comm, inv_eq_iff_eq_inv, inv_div, eq_div_iff, mul_comm]
    · exact c'
    · intro h; rw [h, zero_mul] at c'; exact hX c'.symm
  rw [jointEntropy, made_sum (B := B) ρ fun y => -Real.log (part (V := fun _ => B) (made B ρ) S fun i => y i)]
  simp only [pt, Real.log_inv, neg_neg, Real.log_pow, sum_const, card_univ, nsmul_eq_mul]
  field_simp

end Made

end AISafetyAtlas.Learning.SharedRules

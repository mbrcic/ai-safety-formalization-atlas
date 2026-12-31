module

public import AISafetyAtlas.Learning.HeuristicArguments

import Mathlib.Tactic

/-!
# Examples: estimates that arguments can make worse

* `two_worlds_additive`, `three_worlds_not_additive` -- the middle of the bounds is additive over two possible worlds and not over
  three; `print_products` is print's case.
* `unbounded_error` -- for `±1` terms on `2m + 1` points with sum `1`, computing the `m` terms equal to `−1` gives an error `m + 1`.
* `general_terms` -- terms `5, −1, −2`: computing the two negative ones misses the sum `2` by `5`.
* `three_signs` -- print's §4.1: of the eight sign patterns of `A, B, C`, two have `A` of the sign opposite to `A + B + C`.
* `print_debate`, `linear_debate` -- the debate of E.3 at print's constants with `s = 3/4`, and at `s = 1` with positions `2i + 3`
  and `i + 1`, outside print's range of `s`.
* `alternating_oscillates` -- the terms `(−1)^x` swing forever.
* `incoherent_not_complete`, `coherent_not_complete` -- diagonalization for an assignment that does not satisfy `P(¬φ) = 1 − P(φ)`,
  and for one that does.
* `sure_of_every_truth` -- **the claim of C.5 is false for `inf sup`**: an estimate that goes up and down forever.
* `never_sure` -- the claim for `sup inf`, for one estimator.
* `settled_not_sure`, `swing_has_to_swing` -- the corrected claim for `inf sup`: an estimate that settles misses a truth, and one that misses none has to swing.
-/

namespace AISafetyAtlas.Examples.Learning.HeuristicArguments

open Finset Filter Topology

/-- Over two possible worlds the middle of the bounds is additive. -/
public theorem two_worlds_additive (q r : Bool → ℝ) :
    AISafetyAtlas.Learning.HeuristicArguments.midrange (q + r) =
      AISafetyAtlas.Learning.HeuristicArguments.midrange q + AISafetyAtlas.Learning.HeuristicArguments.midrange r :=
  (AISafetyAtlas.Learning.HeuristicArguments.midrange_add_iff (W := Bool)).2 (by simp) q r

/-- Over three possible worlds it is not. -/
public theorem three_worlds_not_additive :
    ¬ ∀ q r : Fin 3 → ℝ, AISafetyAtlas.Learning.HeuristicArguments.midrange (q + r) =
      AISafetyAtlas.Learning.HeuristicArguments.midrange q + AISafetyAtlas.Learning.HeuristicArguments.midrange r := by
  rw [AISafetyAtlas.Learning.HeuristicArguments.midrange_add_iff]; simp

/-- **Print's §3.1.** The four products get `1/2` each, so their estimates add up to `2`, while their sum, `1` in every world, gets `1`. -/
public theorem print_products :
    4 * AISafetyAtlas.Learning.HeuristicArguments.midrange
        (fun w : Bool × Bool => (if w.1 then (1 : ℝ) else 0) * (if w.2 then 1 else 0)) ≠
      AISafetyAtlas.Learning.HeuristicArguments.midrange (fun _ : Bool × Bool => (1 : ℝ)) := by
  rw [AISafetyAtlas.Learning.HeuristicArguments.products_midrange.1,
    AISafetyAtlas.Learning.HeuristicArguments.products_midrange.2]
  norm_num

/-- The terms `5, −1, −2`: computing the two negative ones misses the sum `2` by `5`, worse than the estimate `0`. -/
public theorem general_terms :
    |∑ x ∈ ({1, 2} : Finset (Fin 3)), ![(5 : ℝ), -1, -2] x - ∑ x, ![(5 : ℝ), -1, -2] x| = 5 ∧
      |∑ x, ![(5 : ℝ), -1, -2] x| < |∑ x ∈ ({1, 2} : Finset (Fin 3)), ![(5 : ℝ), -1, -2] x - ∑ x, ![(5 : ℝ), -1, -2] x| := by
  have h : ∀ x ∈ ({1, 2} : Finset (Fin 3)), ![(5 : ℝ), -1, -2] x * ∑ y, ![(5 : ℝ), -1, -2] y < 0 := by
    simp [Fin.sum_univ_succ]; norm_num
  refine ⟨?_, AISafetyAtlas.Learning.HeuristicArguments.abs_sum_lt _ _ h ⟨1, by simp⟩⟩
  rw [AISafetyAtlas.Learning.HeuristicArguments.abs_sub_sum_eq _ _ h]
  simp [Fin.sum_univ_succ]; norm_num

/-- `m + 1` terms equal to `1` and `m` equal to `−1`. -/
@[expose] public def signs (m : ℕ) (x : Fin (2 * m + 1)) : ℝ := if x.val ≤ m then 1 else -1

private theorem sum_signs (m : ℕ) : ∑ x, signs m x = 1 := by
  change ∑ x : Fin (2 * m + 1), (fun i : ℕ => if i ≤ m then (1 : ℝ) else -1) x.val = 1
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ m then (1 : ℝ) else -1), sum_ite, sum_const, sum_const]
  have h1 : (filter (fun i => i ≤ m) (range (2 * m + 1))).card = m + 1 := by
    rw [show filter (fun i => i ≤ m) (range (2 * m + 1)) = range (m + 1) by ext i; simp; omega, card_range]
  have h2 : (filter (fun i => ¬ i ≤ m) (range (2 * m + 1))).card = m := by
    rw [show filter (fun i => ¬ i ≤ m) (range (2 * m + 1)) = Ico (m + 1) (2 * m + 1) by ext i; simp; omega,
      Nat.card_Ico]; omega
  rw [h1, h2]; simp

/-- **The error is unbounded.** For `±1` terms on `2m + 1` points with sum `1`, computing the `m` terms equal to `−1` misses by
`m + 1`. -/
public theorem unbounded_error (m : ℕ) :
    |∑ x ∈ univ.filter (fun x : Fin (2 * m + 1) => m < x.val), signs m x - ∑ x, signs m x| = 1 + m := by
  have h := AISafetyAtlas.Learning.HeuristicArguments.abs_sub_sum_eq_card (univ : Finset (Fin (2 * m + 1))) (signs m)
    (fun x _ => by unfold signs; split_ifs <;> simp) (S := univ.filter fun x : Fin (2 * m + 1) => m < x.val)
    (filter_subset _ _) (fun x hx => by
      rw [sum_signs, mul_one]; simp only [mem_filter] at hx; simp only [signs, if_neg (not_le.2 hx.2)]; norm_num)
  rw [h, sum_signs]
  have : (univ.filter fun x : Fin (2 * m + 1) => m < x.val).card = m := by
    rw [card_filter]
    change ∑ x : Fin (2 * m + 1), (fun i : ℕ => if m < i then 1 else 0) x.val = m
    rw [Fin.sum_univ_eq_sum_range (fun i => if m < i then 1 else 0), ← card_filter,
      show filter (fun i => m < i) (range (2 * m + 1)) = Ico (m + 1) (2 * m + 1) by ext i; simp; omega, Nat.card_Ico]
    omega
  rw [this]; simp

/-- **Print's §4.1.** Of the eight sign patterns of `A, B, C`, two have `A` of the sign opposite to `A + B + C`; for them computing
`A` makes the estimate worse. -/
public theorem three_signs :
    (univ.filter fun ω : Fin 3 → Bool =>
      (if ω 0 then (1 : ℤ) else -1) * ∑ i, (if ω i then (1 : ℤ) else -1) < 0).card = 2 := by
  decide

/-- **The debate of E.3 at print's constants**, `u = 2`, `v = 1`, positions `3i` and `3i/2`, and `s = 3/4`. -/
public theorem print_debate :
    Tendsto (fun N => ∑ i ∈ range N, (2 / (3 * ((i : ℝ) + 1)) ^ (3 / 4 : ℝ) - 1 / (3 / 2 * ((i : ℝ) + 1)) ^ (3 / 4 : ℝ)))
      atTop atTop := by
  refine AISafetyAtlas.Learning.HeuristicArguments.debate_tendsto_atTop (α := 3) (β := 3 / 2) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_
  · rw [Real.div_rpow (by norm_num) (by norm_num), one_mul, mul_div_assoc', lt_div_iff₀ (by positivity)]
    have : (2 : ℝ) ^ (3 / 4 : ℝ) < 2 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    rw [Real.rpow_one] at this
    nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 3 by norm_num) (3 / 4)]
  · exact tendsto_const_nhds.congr fun i => by field_simp
  · exact tendsto_const_nhds.congr fun i => by field_simp

/-- **The debate at `s = 1`**, outside print's range, with positions `2i + 3` and `i + 1`, which are only asymptotically linear in
the first case. -/
public theorem linear_debate :
    Tendsto (fun N => ∑ i ∈ range N, (3 / (2 * ((i : ℝ) + 1) + 1) ^ (1 : ℝ) - 1 / ((i : ℝ) + 1) ^ (1 : ℝ))) atTop atTop := by
  refine AISafetyAtlas.Learning.HeuristicArguments.debate_tendsto_atTop (α := 2) (β := 1) le_rfl (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_
  · have h : Tendsto (fun i : ℕ => 2 + 1 / ((i : ℝ) + 1)) atTop (𝓝 (2 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h
    exact h.congr fun i => by field_simp
  · exact tendsto_const_nhds.congr fun i => by field_simp

/-- **The terms `(−1)^x` swing forever**: from any finite set, a growing chain of finite sets whose sums are alternately below
`−M` and above `M`. -/
public theorem alternating_oscillates (S : Finset ℕ) (M : ℝ) :
    ∃ T : ℕ → Finset ℕ, Monotone T ∧ S ⊆ T 0 ∧
      ∀ k, ∑ x ∈ T (2 * k), (-1 : ℝ) ^ x < -M ∧ M < ∑ x ∈ T (2 * k + 1), (-1 : ℝ) ^ x := by
  refine AISafetyAtlas.Learning.HeuristicArguments.exists_oscillating ?_ ?_ S M
  · intro h
    have h1 := h.tendsto_atTop_zero.comp (show StrictMono fun k : ℕ => 2 * k + 1 from fun a b h => by simp only; omega).tendsto_atTop
    have e : ((fun x : ℕ => if (-1 : ℝ) ^ x < 0 then -(-1 : ℝ) ^ x else 0) ∘ fun k : ℕ => 2 * k + 1) = fun _ => 1 := by
      funext k; simp [pow_succ, pow_mul]
    rw [e] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
  · intro h
    have h1 := h.tendsto_atTop_zero.comp (show StrictMono fun k : ℕ => 2 * k from fun a b h => by simp only; omega).tendsto_atTop
    have e : ((fun x : ℕ => if 0 < (-1 : ℝ) ^ x then (-1 : ℝ) ^ x else 0) ∘ fun k : ℕ => 2 * k) = fun _ => 1 := by
      funext k; simp [pow_mul]
    rw [e] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- **Diagonalization without the complement rule.** On two sentences, `P(true) = 1/2` and `P(false) = 0`, so `P(¬φ) = 1 − P(φ)`
fails; the sentence `true` is true exactly when it gets less than `1`, and the assignment misses a truth. -/
public theorem incoherent_not_complete :
    ¬ ∀ φ : Bool, φ = true → (fun b : Bool => if b then (1 / 2 : ℝ) else 0) φ = 1 :=
  AISafetyAtlas.Learning.HeuristicArguments.not_complete (fun φ : Bool => φ = true) _ not (by simp)
    (fun φ h => by cases φ <;> simp at h ⊢) (G := true) (by norm_num)

/-- An estimate that goes up and down forever: it is `1` for the sentences on one side while the number of arguments is even, and for the
others while it is odd. -/
@[expose] public def swing {Φ : Type*} (side : Φ → Bool) (φ : Φ) (S : Finset ℕ) : ℝ := if (S.card % 2 = 0) = (side φ = true) then 1 else 0

/-- **The claim of C.5 for `inf sup` is false.** Let each sentence be on one of two sides and its negation on the other, as in any language when one
counts the negation signs in front. Then the estimate `swing` has `Ẽ(¬φ) = 1 − Ẽ(φ)` for every set of arguments, and `inf sup Ẽ(φ) = 1` for every sentence, so
for every true one. A sentence `G` that is true exactly when `inf sup Ẽ(G) < 1` may exist: it is false, and `¬G` has `inf sup = 1` and not `0`. -/
public theorem sure_of_every_truth {Φ : Type*} {neg : Φ → Φ} {side : Φ → Bool} (h : ∀ φ, side (neg φ) = !side φ) :
    (∀ φ S, swing side (neg φ) S = 1 - swing side φ S) ∧ ∀ φ, AISafetyAtlas.Learning.HeuristicArguments.infSup (swing side) φ = 1 := by
  refine ⟨fun φ S => ?_, fun φ => ?_⟩
  · unfold swing; rw [h]
    by_cases hS : S.card % 2 = 0 <;> cases side φ <;> simp [hS]
  · have le (S : Finset ℕ) : swing side φ S ≤ 1 := by unfold swing; split_ifs <;> norm_num
    have hits (S : Finset ℕ) : ∃ T, swing side φ (S ∪ T) = 1 := by
      by_cases hS : (S.card % 2 = 0) = (side φ = true)
      · exact ⟨∅, by simp [swing, hS]⟩
      · obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset S
        refine ⟨{n}, ?_⟩
        have hc : (S ∪ {n}).card = S.card + 1 := by rw [card_union_of_disjoint (by simpa using hn)]; simp
        unfold swing
        rw [hc, if_pos]
        cases hs : side φ <;> simp only [hs, eq_iff_iff, iff_true, Bool.false_eq_true, iff_false] at hS ⊢ <;> omega
    have sup (S : Finset ℕ) : ⨆ T : Finset ℕ, swing side φ (S ∪ T) = 1 := by
      obtain ⟨T, hT⟩ := hits S
      exact le_antisymm (ciSup_le fun T => le _) (hT ▸ le_ciSup (f := fun T => swing side φ (S ∪ T)) ⟨1, by rintro _ ⟨T, rfl⟩; exact le _⟩ T)
    simp [AISafetyAtlas.Learning.HeuristicArguments.infSup, sup]

/-- **C.5 for `sup inf`, for one estimator**: the estimate `1/2` for both sentences whatever the arguments are. The sentence `true` is true exactly when its
`inf sup` is less than `1`, and no arguments make the estimate sure of it. -/
public theorem never_sure : ¬ ∀ φ : Bool, φ = true → AISafetyAtlas.Learning.HeuristicArguments.supInf (fun _ (_ : Finset ℕ) => (1 / 2 : ℝ)) φ = 1 :=
  AISafetyAtlas.Learning.HeuristicArguments.not_all_supInf_eq_one (fun _ _ => by norm_num) (fun _ _ => by norm_num) (neg := not) (fun _ _ => by norm_num)
    (truth := fun φ => φ = true) (by simp) (G := true) (by simp [AISafetyAtlas.Learning.HeuristicArguments.infSup]; norm_num)

/-- **C.5 for `inf sup`, corrected, for the same estimator**: its estimate does not swing at all, and it misses a truth. -/
public theorem settled_not_sure : ¬ ∀ φ : Bool, φ = true → AISafetyAtlas.Learning.HeuristicArguments.infSup (fun _ (_ : Finset ℕ) => (1 / 2 : ℝ)) φ = 1 :=
  AISafetyAtlas.Learning.HeuristicArguments.not_all_infSup_eq_one (fun _ _ => by norm_num) (fun _ _ => by norm_num) (neg := not) (fun _ _ => by norm_num)
    (truth := fun φ => φ = true) (by simp) (G := true) (by simp [AISafetyAtlas.Learning.HeuristicArguments.infSup]; norm_num)
    (by simp [AISafetyAtlas.Learning.HeuristicArguments.infSup, AISafetyAtlas.Learning.HeuristicArguments.supInf])

/-- **An estimate that is sure of every truth has to swing**: `swing` has `inf sup = 1` for every sentence, and then its `sup inf` is `0` for the false one, which is true exactly when its `inf sup` is less than `1`. -/
public theorem swing_has_to_swing : AISafetyAtlas.Learning.HeuristicArguments.supInf (swing (id : Bool → Bool)) false = 0 := by
  obtain ⟨h1, h2⟩ := sure_of_every_truth (neg := not) (side := (id : Bool → Bool)) fun _ => rfl
  exact (AISafetyAtlas.Learning.HeuristicArguments.swings_of_all_infSup_eq_one (fun φ S => by unfold swing; split_ifs <;> norm_num) (fun φ S => by unfold swing; split_ifs <;> norm_num) h1
    (truth := fun φ => φ = true) (by simp) (G := false) (by simp [h2]) fun φ _ => h2 φ).2

/-- **One number per sentence**: `P(true) = P(false) = 1/2` satisfies `P(¬φ) = 1 − P(φ)`, the sentence `true` is true exactly when it gets
less than `1`, and the assignment misses a truth. -/
public theorem coherent_not_complete : ¬ ∀ φ : Bool, φ = true → (fun _ : Bool => (1 / 2 : ℝ)) φ = 1 :=
  AISafetyAtlas.Learning.HeuristicArguments.not_complete_of_compl (fun φ : Bool => φ = true) _ not (by simp)
    (fun _ => by norm_num) (G := true) (by norm_num)

end AISafetyAtlas.Examples.Learning.HeuristicArguments

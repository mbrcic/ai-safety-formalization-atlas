module

public import AISafetyAtlas.Learning.StepwiseSimplification
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# The errors over all budgets, added up

An estimator gets a budget `m`. A good one should beat sampling, and not only at one budget. A way to say this is to add up its squared errors over all budgets
`m = 1, 2, …`: for sampling, with an error like `1 / m`, the sum is infinite. Here it is finite, for the mean over all inputs of a product of random functions
of `n` bits, such as the share of inputs that meet all clauses of a random formula.

The estimator multiplies the functions one at a time and simplifies after each, as in `AISafetyAtlas.Learning.StepwiseSimplification`. It keeps the `m` parities of
the bits that matter most for the functions still to come.

* `exists_labels` -- the core, for coefficients at labels from any finite commutative group: labels add up when factors are multiplied. The squared errors for all budgets add up to at most
  the mean square of the whole product, less that of the coefficient that is asked for.
* `exists_estimates` -- **for functions of bits the errors over all budgets add up to at most the error of one sample.** So with a budget of `m` the error is at most that of
  `m` samples, for each `m`; it does not grow with `m`; and from `m = 2 ^ n` on it is `0`.
* `sampleError_le` -- the error of one sample is at most the product of the mean squares, whatever the number of factors.

Why it is so: the coefficient that is asked for is a sum over walks through the labels, and what is lost are the walks that leave the `m` best labels. A walk that is at a label of
rank `m` has passed over `m - 1` labels from which another end was at least as likely. Each other end pays for this only once.

## Scope

* The functions are independent, their laws are known, and their second moments do not change if all inputs are shifted, for example as all signs in a clause are drawn evenly.
  The laws may differ from function to function.
* The errors are means over the draw of the functions. Nothing is said about one given formula, or about a trained network.
* **A budget counts the parities that are kept, not the time.** For clauses of `k` bits one step can be done in a time of about `m k`; this is in the source and is not formalized here.
* The projections are shown to exist, from the laws alone. How to find them is not treated.
* `exists_labels` needs that the coefficients of one function at different labels are uncorrelated.

## Provenance

A. Basu and others, *Outperforming Monte Carlo in the average case using mechanistic estimators* (Alignment Research Center, 2026), Theorem 5.1 and Lemma 5.3: the case of random
formulas with `L` clauses of `k` distinct bits each, with the bound `(1 - 2 ^ (-k)) ^ L`, and in the proof the same bound less the mean square of the answer. The proof here follows theirs; the case
of formulas is `AISafetyAtlas.Examples.Learning.ErrorOverAllBudgets`. That any independent functions with this symmetry and any finite commutative group of labels are allowed comes from reading the
proof. No novelty is claimed.
-/

namespace AISafetyAtlas.Learning.ErrorOverAllBudgets

open MeasureTheory ProbabilityTheory Finset

/-! ## Walks over labels -/

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [AddCommGroup Γ]

/-- The total weight of the walks of `d` steps from `S` to `0`, if the step with `d` steps left after it moves by `S` with the weight `u d S`. -/
private noncomputable def ahead (u : ℕ → Γ → ℝ) : ℕ → Γ → ℝ
  | 0, S => if S = 0 then 1 else 0
  | d + 1, S => ∑ T, u d (T - S) * ahead u d T

/-- The part of this weight that is cut, if with `d` steps left only the labels `S` with `r d S < m` are kept. -/
private noncomputable def lost (u : ℕ → Γ → ℝ) (r : ℕ → Γ → ℕ) (m : ℕ) : ℕ → Γ → ℝ
  | 0, S => if r 0 S < m then 0 else ahead u 0 S
  | d + 1, S => if r (d + 1) S < m then ∑ T, u d (T - S) * lost u r m d T else ahead u (d + 1) S

variable {u : ℕ → Γ → ℝ} {r : ℕ → Γ → ℕ}

private theorem ahead_nonneg (hu : ∀ d S, 0 ≤ u d S) (d : ℕ) (S : Γ) : 0 ≤ ahead u d S := by
  induction d generalizing S with
  | zero => rw [ahead]; split_ifs <;> norm_num
  | succ d ih => exact sum_nonneg fun T _ => mul_nonneg (hu _ _) (ih T)

private theorem lost_nonneg (hu : ∀ d S, 0 ≤ u d S) (m d : ℕ) (S : Γ) : 0 ≤ lost u r m d S := by
  induction d generalizing S with
  | zero => rw [lost]; split_ifs; exacts [le_rfl, ahead_nonneg hu _ _]
  | succ d ih => rw [lost]; split_ifs; exacts [sum_nonneg fun T _ => mul_nonneg (hu _ _) (ih T), ahead_nonneg hu _ _]

private theorem lost_le (hu : ∀ d S, 0 ≤ u d S) (m d : ℕ) (S : Γ) : lost u r m d S ≤ ahead u d S := by
  induction d generalizing S with
  | zero => rw [lost]; split_ifs; exacts [ahead_nonneg hu _ _, le_rfl]
  | succ d ih =>
    rw [lost]; split_ifs
    exacts [sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (ih T) (hu _ _), le_rfl]

private theorem lost_antitone (hu : ∀ d S, 0 ≤ u d S) {m n : ℕ} (h : m ≤ n) (d : ℕ) (S : Γ) : lost u r n d S ≤ lost u r m d S := by
  induction d generalizing S with
  | zero =>
    rw [lost, lost]; split_ifs
    exacts [le_rfl, ahead_nonneg hu _ _, by omega, le_rfl]
  | succ d ih =>
    by_cases a : r (d + 1) S < m
    · rw [lost, lost, if_pos a, if_pos (by omega)]
      exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (ih T) (hu _ _)
    · have := lost_le (r := r) hu n (d + 1) S
      conv_rhs => rw [lost, if_neg a]
      exact this

/-- Walks to another end `y`. -/
private theorem sum_ahead (d : ℕ) (S : Γ) (t : Finset Γ) :
    ∑ T, u d (T - S) * ∑ y ∈ t, ahead u d (T - y) = ∑ y ∈ t, ahead u (d + 1) (S - y) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [ahead]
  refine (sum_congr rfl fun T _ => ?_).trans (Equiv.sum_comp (Equiv.subRight y) fun T => u d (T - (S - y)) * ahead u d T)
  simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right]

private theorem charge (hu : ∀ d S, 0 ≤ u d S) {d : ℕ} {S : Γ} (hr : ∀ T, r d T < r d S → ahead u d S ≤ ahead u d T)
    (hc : r d S ≤ #{T | r d T < r d S}) (N : ℕ) {K : ℕ → ℝ} (hl : ∀ m, lost u r m d S = if r d S < m then K m else ahead u d S)
    (hK : ∀ V : Finset Γ, 0 ∉ V → ∑ m ∈ Ico (#V + 1) N, K m ≤ ∑ y ∈ (insert 0 V)ᶜ, ahead u d (S - y)) (U : Finset Γ) (hU : 0 ∉ U) :
    ∑ m ∈ Ico (#U + 1) N, lost u r m d S ≤ ∑ y ∈ (insert 0 U)ᶜ, ahead u d (S - y) := by
  set P : Finset Γ := ({T | r d T < r d S} : Finset Γ).image fun T => S - T with hP
  have mP {y : Γ} : y ∈ P ↔ r d (S - y) < r d S := by
    simp only [hP, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨by rintro ⟨T, h, rfl⟩; simpa using h, fun h => ⟨S - y, h, by simp⟩⟩
  have cP : #P = #{T | r d T < r d S} := card_image_of_injective _ fun a b h => sub_right_injective h
  have zP : (0 : Γ) ∉ P := by simp [mP]
  have zV : (0 : Γ) ∉ U ∪ P := by simp [hU, zP]
  have cV : #(U ∪ P) = #U + #(P \ U) := by rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
  have cPV : #P ≤ #(U ∪ P) := card_le_card subset_union_right
  have a0 (T : Γ) := ahead_nonneg hu d T
  calc ∑ m ∈ Ico (#U + 1) N, lost u r m d S
      ≤ ∑ m ∈ Ico (#U + 1) (#(U ∪ P) + 1) ∪ Ico (#(U ∪ P) + 1) N, lost u r m d S :=
        sum_le_sum_of_subset_of_nonneg (fun m => by simp only [mem_union, mem_Ico]; omega) fun m _ _ => lost_nonneg hu _ _ _
    _ = ∑ m ∈ Ico (#U + 1) (#(U ∪ P) + 1), lost u r m d S + ∑ m ∈ Ico (#(U ∪ P) + 1) N, lost u r m d S :=
        sum_union (disjoint_left.2 fun m => by simp only [mem_Ico]; omega)
    _ ≤ ∑ y ∈ P \ U, ahead u d (S - y) + ∑ y ∈ (insert 0 (U ∪ P))ᶜ, ahead u d (S - y) := by
        refine add_le_add ?_ ?_
        · refine (sum_le_card_nsmul _ _ (ahead u d S) fun m _ => lost_le hu _ _ _).trans ?_
          rw [Nat.card_Ico, show #(U ∪ P) + 1 - (#U + 1) = #(P \ U) by omega]
          exact card_nsmul_le_sum _ _ _ fun y hy => hr _ (mP.1 (mem_sdiff.1 hy).1)
        · refine (sum_le_sum fun m hm => ?_).trans (hK _ zV)
          rw [hl, if_pos (by rw [mem_Ico] at hm; omega)]
    _ = ∑ y ∈ (insert 0 U)ᶜ, ahead u d (S - y) := by
        rw [← sum_union (disjoint_left.2 fun y => by simp only [mem_sdiff, mem_compl, mem_insert, mem_union]; tauto)]
        refine sum_congr (ext fun y => ?_) fun _ _ => rfl
        have : y ∈ P → y ≠ 0 := fun h e => zP (e ▸ h)
        simp only [mem_sdiff, mem_compl, mem_insert, mem_union]; tauto

/-- **The core.** A walk to `0` that is cut at a label of rank `m` meets `m` labels from which some other end is at least as likely. Each such end is charged once. -/
private theorem sum_lost_le (hu : ∀ d S, 0 ≤ u d S) (hr : ∀ d S T, r d T < r d S → ahead u d S ≤ ahead u d T)
    (hc : ∀ d S, r d S ≤ #{T | r d T < r d S}) (N d : ℕ) (S : Γ) (U : Finset Γ) (hU : 0 ∉ U) :
    ∑ m ∈ Ico (#U + 1) N, lost u r m d S ≤ ∑ y ∈ (insert 0 U)ᶜ, ahead u d (S - y) := by
  induction d generalizing S U with
  | zero =>
    refine charge hu (hr 0 S) (hc 0 S) N (K := fun _ => 0) (fun m => by rw [lost]) (fun V _ => ?_) U hU
    rw [sum_const_zero]; exact sum_nonneg fun y _ => ahead_nonneg hu _ _
  | succ d ih =>
    refine charge hu (hr _ S) (hc _ S) N (K := fun m => ∑ T, u d (T - S) * lost u r m d T) (fun m => by rw [lost]) (fun V hV => ?_) U hU
    rw [sum_comm, ← sum_ahead]
    refine sum_le_sum fun T _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (ih T V hV) (hu _ _)

private theorem sum_ahead_univ (d : ℕ) (S : Γ) : ∑ y, ahead u d (S - y) = ∏ i ∈ range d, ∑ T, u i T := by
  refine (Equiv.sum_comp (Equiv.subLeft S) (ahead u d)).trans ?_
  induction d with
  | zero => simp [ahead]
  | succ d ih =>
    simp only [ahead]
    rw [sum_comm, prod_range_succ, ← ih, sum_mul]
    refine sum_congr rfl fun T _ => ?_
    rw [← sum_mul, mul_comm]
    exact congrArg _ (Equiv.sum_comp (Equiv.subLeft T) (u d))

/-- The same for all budgets from 1 on. -/
private theorem sum_lost_zero (hu : ∀ d S, 0 ≤ u d S) (hr : ∀ d S T, r d T < r d S → ahead u d S ≤ ahead u d T)
    (hc : ∀ d S, r d S ≤ #{T | r d T < r d S}) (N d : ℕ) (S : Γ) :
    ∑ m ∈ range N, lost u r (m + 1) d S ≤ ∏ i ∈ range d, ∑ T, u i T - ahead u d S := by
  have h := sum_lost_le hu hr hc (N + 1) d S ∅ (notMem_empty _)
  rw [card_empty, ← sum_ahead_univ d S, ← sum_Ico_add' (fun m => lost u r m d S) 0 N 1, Nat.Ico_zero_eq_range] at *
  refine h.trans (le_of_eq ?_)
  rw [eq_sub_iff_add_eq, ← sum_compl_add_sum (insert 0 ∅)]; simp

/-- An order of the labels by the weight ahead. -/
private theorem exists_rank (u : ℕ → Γ → ℝ) : ∃ r : ℕ → Γ → ℕ, (∀ d, Function.Injective (r d)) ∧
    (∀ d S T, r d T < r d S → ahead u d S ≤ ahead u d T) ∧ ∀ d S, r d S ≤ #{T | r d T < r d S} := by
  have key (g : Γ → ℝ) : ∃ r : Γ → ℕ, Function.Injective r ∧ (∀ S T, r T < r S → g S ≤ g T) ∧ ∀ S, r S ≤ #{T | r T < r S} := by
    let e := Fintype.equivFin Γ
    let s := Tuple.sort fun i => -g (e.symm i)
    have hs := Tuple.monotone_sort fun i => -g (e.symm i)
    refine ⟨fun S => (s.symm (e S) : ℕ), fun a b h => e.injective (s.symm.injective (Fin.ext h)), fun S T h => ?_, fun S => ?_⟩
    · have := hs (Fin.le_of_lt h)
      simpa [s] using this
    · have : ({T | (s.symm (e T) : ℕ) < s.symm (e S)} : Finset Γ) = (univ.filter fun j => j < s.symm (e S)).map (s.trans e.symm).toEmbedding := by
        ext T
        simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply, Fin.val_fin_lt]
        exact ⟨fun h => ⟨_, h, by simp⟩, by rintro ⟨a, h, rfl⟩; simpa using h⟩
      rw [this, card_map, show (univ.filter fun j => j < s.symm (e S)) = Iio (s.symm (e S)) by ext j; simp, Fin.card_Iio]
  choose r a b c using fun d => key (ahead u d)
  exact ⟨r, a, b, c⟩
/-- What is lost of the weight of the walks from `S`, if `S` itself is kept. -/
private noncomputable def loss (u : ℕ → Γ → ℝ) (r : ℕ → Γ → ℕ) (m : ℕ) : ℕ → Γ → ℝ
  | 0, _ => 0
  | d + 1, S => ∑ T, u d (T - S) * lost u r m d T

private theorem lost_eq (m d : ℕ) (S : Γ) : lost u r m d S = if r d S < m then loss u r m d S else ahead u d S := by
  cases d <;> rfl

private theorem loss_le_lost (hu : ∀ d S, 0 ≤ u d S) (m d : ℕ) (S : Γ) : loss u r m d S ≤ lost u r m d S := by
  cases d with
  | zero => exact lost_nonneg hu _ _ _
  | succ d =>
    rw [lost, loss]; split_ifs
    exacts [le_rfl, sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (lost_le hu _ _ _) (hu _ _)]

private theorem loss_antitone (hu : ∀ d S, 0 ≤ u d S) (d : ℕ) (S : Γ) : Antitone fun m => loss u r m d S := by
  intro a b h
  cases d with
  | zero => exact le_rfl
  | succ d => exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (lost_antitone hu h d T) (hu _ _)

private theorem loss_eq_zero {m : ℕ} (h : ∀ d S, r d S < m) (d : ℕ) (S : Γ) : loss u r m d S = 0 := by
  induction d generalizing S with
  | zero => rfl
  | succ d ih => exact sum_eq_zero fun T _ => by rw [lost_eq, if_pos (h d T), ih, mul_zero]

/-! ## Random coefficients -/

/-- The coefficients of a product, multiplied up one factor at a time: factor `i` has the coefficient `c i S` at the label `S`, labels add up, and after factor `i`
only the labels in `C i` are kept. -/
@[expose] public def coefficients (c : ℕ → Γ → ℝ) (C : ℕ → Finset Γ) : ℕ → Γ → ℝ
  | 0, S => if S = 0 then 1 else 0
  | n + 1, T => if T ∈ C n then ∑ S, c n (T - S) * coefficients c C n S else 0

/-- What a unit at `S` with `d` factors left adds to the coefficient at `0` after `k` factors. -/
private def backward (k : ℕ) (c : ℕ → Γ → ℝ) (C : ℕ → Finset Γ) : ℕ → Γ → ℝ
  | 0, S => if S = 0 then 1 else 0
  | d + 1, S => ∑ T, c (k - 1 - d) (T - S) * if T ∈ C (k - 1 - d) then backward k c C d T else 0

private theorem coefficients_eq (c : ℕ → Γ → ℝ) (C : ℕ → Finset Γ) (k : ℕ) : coefficients c C k 0 = backward k c C k 0 := by
  have key (n : ℕ) (hn : n ≤ k) : ∑ S, coefficients c C n S * backward k c C (k - n) S = backward k c C k 0 := by
    induction n with
    | zero => simp [coefficients]
    | succ n ih =>
      rw [← ih (by omega), show k - n = k - (n + 1) + 1 by omega]
      simp only [coefficients, backward, show k - 1 - (k - (n + 1)) = n by omega, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      split_ifs
      · rw [sum_mul]; exact sum_congr rfl fun S _ => by ring
      · simp
  have := key k le_rfl
  rw [← this, Nat.sub_self]; simp [backward]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Independent random factors, given by their coefficients. The coefficients of one factor at different labels are uncorrelated. -/
public structure RandomCoefficients (μ : Measure Ω) (c : ℕ → Ω → Γ → ℝ) : Prop where
  measurable : ∀ i, Measurable (c i)
  memLp : ∀ i S, MemLp (fun ω => c i ω S) 2 μ
  indep : iIndepFun c μ
  uncorrelated : ∀ i S T, S ≠ T → ∫ ω, c i ω S * c i ω T ∂μ = 0

variable [IsProbabilityMeasure μ] {c : ℕ → Ω → Γ → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem integral_step {a p q : Ω → Γ → ℝ} (ha : ∀ S, MemLp (fun ω => a ω S) 2 μ) (unc : ∀ S T, S ≠ T → ∫ ω, a ω S * a ω T ∂μ = 0)
    (hp : ∀ S, MemLp (fun ω => p ω S) 2 μ) (hq : ∀ S, MemLp (fun ω => q ω S) 2 μ) (h : IndepFun a (fun ω => (p ω, q ω)) μ) {g : Γ → ℝ}
    (diag : ∀ T T', ∫ ω, p ω T * q ω T' ∂μ = if T = T' then g T else 0) (S S' : Γ) :
    ∫ ω, (∑ T, a ω (T - S) * p ω T) * (∑ T, a ω (T - S') * q ω T) ∂μ = if S = S' then ∑ T, (∫ ω, a ω (T - S) ^ 2 ∂μ) * g T else 0 := by
  have ind (T T' : Γ) : IndepFun (fun ω => a ω (T - S) * a ω (T' - S')) (fun ω => p ω T * q ω T') μ :=
    h.comp (φ := fun b : Γ → ℝ => b (T - S) * b (T' - S')) (ψ := fun b : (Γ → ℝ) × (Γ → ℝ) => b.1 T * b.2 T') (by fun_prop) (by fun_prop)
  have i1 (T T' : Γ) := (ha (T - S)).integrable_mul (ha (T' - S'))
  have i2 (T T' : Γ) := (hp T).integrable_mul (hq T')
  have int (T T' : Γ) : Integrable (fun ω => a ω (T - S) * a ω (T' - S') * (p ω T * q ω T')) μ := (ind T T').integrable_mul (i1 T T') (i2 T T')
  have e (ω : Ω) : (∑ T, a ω (T - S) * p ω T) * (∑ T, a ω (T - S') * q ω T) = ∑ T, ∑ T', a ω (T - S) * a ω (T' - S') * (p ω T * q ω T') := by
    rw [sum_mul_sum]; exact sum_congr rfl fun T _ => sum_congr rfl fun T' _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun T _ => integrable_finsetSum _ fun T' _ => int T T']
  have t (T : Γ) : ∫ ω, ∑ T', a ω (T - S) * a ω (T' - S') * (p ω T * q ω T') ∂μ = (∫ ω, a ω (T - S) * a ω (T - S') ∂μ) * g T := by
    rw [integral_finsetSum _ fun T' _ => int T T', sum_congr rfl fun T' _ => (ind T T').integral_fun_mul_eq_mul_integral (i1 T T').1 (i2 T T').1]
    simp [diag]
  simp only [t]
  split_ifs with hS
  · subst hS; simp only [sq]
  · exact sum_eq_zero fun T _ => by rw [unc _ _ fun h => hS (sub_right_injective h), zero_mul]

omit [DecidableEq Γ] [IsProbabilityMeasure μ] in
private theorem memLp_sum {a p : Ω → Γ → ℝ} (ha : ∀ S, MemLp (fun ω => a ω S) 2 μ) (hp : ∀ S, MemLp (fun ω => p ω S) 2 μ) (h : IndepFun a p μ) (S : Γ) :
    MemLp (fun ω => ∑ T, a ω (T - S) * p ω T) 2 μ := by
  refine memLp_finsetSum _ fun T _ => ?_
  have ind : IndepFun (fun ω => a ω (T - S) ^ 2) (fun ω => p ω T ^ 2) μ :=
    h.comp (φ := fun b : Γ → ℝ => b (T - S) ^ 2) (ψ := fun b : Γ → ℝ => b T ^ 2) (by fun_prop) (by fun_prop)
  refine (memLp_two_iff_integrable_sq (f := fun ω => a ω (T - S) * p ω T) ((ha _).1.mul (hp T).1)).2 ?_
  exact (ind.integrable_mul (ha _).integrable_sq (hp T).integrable_sq).congr (Filter.Eventually.of_forall fun ω => by simp only [Pi.mul_apply]; ring)

omit [IsProbabilityMeasure μ] in
/-- What the last `d` factors make is independent of the factor before them. -/
private theorem indep_backward (h : RandomCoefficients μ c) (k : ℕ) (C C' : ℕ → Finset Γ) {d : ℕ} (hd : d < k) :
    IndepFun (c (k - 1 - d)) (fun ω => (backward k (fun i => c i ω) C d, backward k (fun i => c i ω) C' d)) μ := by
  have key (d : ℕ) (hd : d ≤ k) : ∃ φ : ((i : Finset.Ico (k - d) k) → Γ → ℝ) → (Γ → ℝ) × (Γ → ℝ), Measurable φ ∧
      ∀ a : ℕ → Γ → ℝ, (backward k a C d, backward k a C' d) = φ fun i => a i := by
    induction d with
    | zero => exact ⟨fun _ => (fun S => if S = 0 then 1 else 0, fun S => if S = 0 then 1 else 0), measurable_const, fun a => rfl⟩
    | succ d ih =>
      obtain ⟨φ, hφ, e⟩ := ih (by omega)
      let z' : ((i : Finset.Ico (k - (d + 1)) k) → Γ → ℝ) → (i : Finset.Ico (k - d) k) → Γ → ℝ := fun z i =>
        z ⟨i, Finset.mem_Ico.2 ⟨by have := (Finset.mem_Ico.1 i.2).1; omega, (Finset.mem_Ico.1 i.2).2⟩⟩
      have hz : Measurable z' := by fun_prop
      have hl : k - 1 - d ∈ Finset.Ico (k - (d + 1)) k := Finset.mem_Ico.2 (by omega)
      have go (D : ℕ → Finset Γ) (f : ((i : Finset.Ico (k - (d + 1)) k) → Γ → ℝ) → Γ → ℝ) (hf : Measurable f) :
          Measurable fun z (S : Γ) => ∑ T, z ⟨_, hl⟩ (T - S) * if T ∈ D (k - 1 - d) then f z T else 0 := by
        refine measurable_pi_lambda _ fun S => Finset.measurable_fun_sum _ fun T _ => Measurable.mul (by fun_prop) ?_
        split_ifs
        · exact (measurable_pi_apply T).comp hf
        · exact measurable_const
      refine ⟨_, (go C (fun z => (φ (z' z)).1) (hφ.comp hz).fst).prodMk (go C' (fun z => (φ (z' z)).2) (hφ.comp hz).snd), fun a => ?_⟩
      have e' : (backward k a C d, backward k a C' d) = φ (z' fun i => a i) := e a
      simp only [← e']; rfl
  obtain ⟨φ, hφ, e⟩ := key d hd.le
  have pr : Measurable fun z : (({k - 1 - d} : Finset ℕ) → Γ → ℝ) => z ⟨k - 1 - d, Finset.mem_singleton_self _⟩ := by fun_prop
  have g := (h.indep.indepFun_finset {k - 1 - d} (Finset.Ico (k - d) k) (by
    rw [Finset.disjoint_singleton_left, Finset.mem_Ico]; omega) h.measurable).comp pr hφ
  have e2 : (fun ω => (backward k (fun i => c i ω) C d, backward k (fun i => c i ω) C' d)) = φ ∘ fun ω (i : Finset.Ico (k - d) k) => c i ω :=
    funext fun ω => e fun i => c i ω
  rw [e2]; exact g

private theorem memLp_backward (h : RandomCoefficients μ c) (k : ℕ) (C : ℕ → Finset Γ) {d : ℕ} (hd : d ≤ k) (S : Γ) :
    MemLp (fun ω => backward k (fun i => c i ω) C d S) 2 μ := by
  induction d generalizing S with
  | zero => exact memLp_const _
  | succ d ih =>
    refine memLp_sum (p := fun ω T => if T ∈ C (k - 1 - d) then backward k (fun i => c i ω) C d T else 0) (h.memLp _) (fun T => ?_)
      ((indep_backward h k C C (Nat.lt_of_succ_le hd)).comp (φ := id) (ψ := fun b : (Γ → ℝ) × (Γ → ℝ) => fun T => if T ∈ C (k - 1 - d) then b.1 T else 0)
        measurable_id (measurable_pi_lambda _ fun T => ?_)) S
    · split_ifs; exacts [ih (by omega) T, memLp_const 0]
    · split_ifs <;> fun_prop

/-- The second moments of what is computed and of what is lost. -/
private theorem moments (h : RandomCoefficients μ c) (k : ℕ) {r : ℕ → Γ → ℕ} {m : ℕ} {C : ℕ → Finset Γ} (hC : ∀ d < k, ∀ T, T ∈ C (k - 1 - d) ↔ r d T < m)
    {u : ℕ → Γ → ℝ} (hu : ∀ d S, u d S = ∫ ω, c (k - 1 - d) ω S ^ 2 ∂μ) {d : ℕ} (hd : d ≤ k) :
    (∀ S S', ∫ ω, (backward k (fun i => c i ω) (fun _ => univ) d S - backward k (fun i => c i ω) C d S) *
      (backward k (fun i => c i ω) (fun _ => univ) d S' - backward k (fun i => c i ω) C d S') ∂μ = if S = S' then loss u r m d S else 0) ∧
    (∃ g : Γ → ℝ, ∀ S S', ∫ ω, (backward k (fun i => c i ω) (fun _ => univ) d S - backward k (fun i => c i ω) C d S) *
      backward k (fun i => c i ω) (fun _ => univ) d S' ∂μ = if S = S' then g S else 0) ∧
    ∀ S S', ∫ ω, backward k (fun i => c i ω) (fun _ => univ) d S * backward k (fun i => c i ω) (fun _ => univ) d S' ∂μ = if S = S' then ahead u d S else 0 := by
  induction d with
  | zero =>
    refine ⟨fun S S' => by simp [backward, loss], ⟨fun _ => 0, fun S S' => by simp [backward]⟩, fun S S' => ?_⟩
    simp only [backward, integral_const, probReal_univ, one_smul, ahead]
    by_cases e : S = S'
    · subst e; simp
    · by_cases z : S = 0 <;> simp_all [eq_comm]
  | succ d ih =>
    have hd' : d < k := by omega
    obtain ⟨i1, ⟨g, i2⟩, i3⟩ := ih hd'.le
    have mA (S) := memLp_backward h k (fun _ => univ) hd'.le S
    have mV (S) := memLp_backward h k C hd'.le S
    have ind := indep_backward h k (fun _ => univ) C hd'
    set F : Ω → Γ → ℝ := fun ω => backward k (fun i => c i ω) (fun _ => univ) d with hF
    set V : Ω → Γ → ℝ := fun ω => backward k (fun i => c i ω) C d with hV
    -- what is lost from `T` on, whether `T` is kept or not
    let D : Ω → Γ → ℝ := fun ω T => F ω T - if T ∈ C (k - 1 - d) then V ω T else 0
    have mD (T) : MemLp (fun ω => D ω T) 2 μ := by
      by_cases t : T ∈ C (k - 1 - d)
      · have e : (fun ω => D ω T) = (fun ω => F ω T) - fun ω => V ω T := by funext ω; simp [D, t]
        rw [e]; exact (mA T).sub (mV T)
      · simpa [D, t] using mA T
    have sF (ω S) : backward k (fun i => c i ω) (fun _ => univ) (d + 1) S = ∑ T, c (k - 1 - d) ω (T - S) * F ω T := by simp [backward, F]
    have sD (ω S) : backward k (fun i => c i ω) (fun _ => univ) (d + 1) S - backward k (fun i => c i ω) C (d + 1) S = ∑ T, c (k - 1 - d) ω (T - S) * D ω T := by
      rw [sF, backward, ← sum_sub_distrib]; exact sum_congr rfl fun T _ => by simp only [D, V]; ring
    have mD' : Measurable fun b : (Γ → ℝ) × (Γ → ℝ) => fun T => b.1 T - if T ∈ C (k - 1 - d) then b.2 T else 0 := by
      refine measurable_pi_lambda _ fun T => ?_
      split_ifs <;> fun_prop
    have eDF (T T') : ∫ ω, D ω T * F ω T' ∂μ = if T = T' then (if T ∈ C (k - 1 - d) then g T else ahead u d T) else 0 := by
      by_cases t : T ∈ C (k - 1 - d)
      · simpa [D, t] using i2 T T'
      · simpa [D, t] using i3 T T'
    have eDD (T T') : ∫ ω, D ω T * D ω T' ∂μ = if T = T' then lost u r m d T else 0 := by
      rw [lost_eq, ← if_congr (hC d hd' T) rfl rfl]
      by_cases t : T ∈ C (k - 1 - d) <;> by_cases t' : T' ∈ C (k - 1 - d)
      · simpa [D, t, t'] using i1 T T'
      · have ne : T ≠ T' := fun e => t' (e ▸ t)
        simpa [D, t, t', ne] using i2 T T'
      · have ne : T ≠ T' := fun e => t (e ▸ t')
        have := i2 T' T
        rw [if_neg ne.symm] at this
        simpa [D, t, t', ne, mul_comm] using this
      · simpa [D, t, t'] using i3 T T'
    simp only [sD]
    simp only [sF]
    have fin (S S' : Γ) (q : Γ → ℝ) : (if S = S' then ∑ T, (∫ ω, c (k - 1 - d) ω (T - S) ^ 2 ∂μ) * q T else 0) = if S = S' then ∑ T, u d (T - S) * q T else 0 := by
      simp only [hu]
    refine ⟨fun S S' => ?_, ⟨_, fun S S' => (integral_step (h.memLp _) (h.uncorrelated _) mD mA (ind.comp measurable_id (mD'.prodMk measurable_fst)) eDF S S')⟩, fun S S' => ?_⟩
    · rw [integral_step (h.memLp _) (h.uncorrelated _) mD mD (ind.comp measurable_id (mD'.prodMk mD')) eDD S S', fin]; rfl
    · rw [integral_step (h.memLp _) (h.uncorrelated _) mA mA (ind.comp measurable_id (measurable_fst.prodMk measurable_fst)) i3 S S', fin]; rfl

/-- The mean squared error of the coefficient at `0` after `k` factors, if after factor `i` only the labels in `C i` are kept. -/
@[expose] public noncomputable def coefficientError (μ : Measure Ω) (c : ℕ → Ω → Γ → ℝ) (C : ℕ → Finset Γ) (k : ℕ) : ℝ :=
  ∫ ω, (coefficients (fun i => c i ω) (fun _ => univ) k 0 - coefficients (fun i => c i ω) C k 0) ^ 2 ∂μ

/-- **The errors over all budgets have a finite sum.** With a budget of `m` labels keep, after each factor, the `m` labels with the largest mean square of what the
factors still to come can make of them. The squared errors for `m = 1, 2, …` then add up to at most the total mean square of the product less the mean square of
its coefficient at `0`. A larger budget is never worse, and a budget for all labels gives the exact value. -/
public theorem exists_labels (h : RandomCoefficients μ c) (k : ℕ) : ∃ C : ℕ → ℕ → Finset Γ, (∀ m i, #(C m i) ≤ m) ∧ (Antitone fun m => coefficientError μ c (C m) k) ∧
    (∀ m, Fintype.card Γ ≤ m → coefficientError μ c (C m) k = 0) ∧ ∀ N, ∑ m ∈ range N, coefficientError μ c (C (m + 1)) k ≤
      ∏ i ∈ range k, ∑ S, ∫ ω, c i ω S ^ 2 ∂μ - ∫ ω, coefficients (fun i => c i ω) (fun _ => univ) k 0 ^ 2 ∂μ := by
  let u : ℕ → Γ → ℝ := fun d S => ∫ ω, c (k - 1 - d) ω S ^ 2 ∂μ
  have u0 (d S) : 0 ≤ u d S := integral_nonneg fun ω => sq_nonneg _
  obtain ⟨r, inj, hr, hc⟩ := exists_rank u
  let C : ℕ → ℕ → Finset Γ := fun m i => {S | r (k - 1 - i) S < m}
  have hC (m d) (hd : d < k) (T : Γ) : T ∈ C m (k - 1 - d) ↔ r d T < m := by simp [C, show k - 1 - (k - 1 - d) = d by omega]
  have e (m : ℕ) : coefficientError μ c (C m) k = loss u r m k 0 := by
    have := (moments h k (hC m) (fun _ _ => rfl) le_rfl).1 (0 : Γ) 0
    rw [if_pos rfl] at this
    simp only [coefficientError, coefficients_eq, sq]; exact this
  have a : ∫ ω, coefficients (fun i => c i ω) (fun _ => univ) k 0 ^ 2 ∂μ = ahead u k 0 := by
    have := (moments h k (hC 0) (fun _ _ => rfl) le_rfl).2.2 (0 : Γ) 0
    rw [if_pos rfl] at this
    simp only [coefficients_eq, sq]; exact this
  have p : ∏ i ∈ range k, ∑ S, ∫ ω, c i ω S ^ 2 ∂μ = ∏ d ∈ range k, ∑ S, u d S := (prod_range_reflect (fun i => ∑ S, ∫ ω, c i ω S ^ 2 ∂μ) k).symm
  refine ⟨C, fun m i => ?_, ?_, fun m hm => ?_, fun N => ?_⟩
  · calc #(C m i) ≤ #(range m) := card_le_card_of_injOn (r (k - 1 - i)) (fun S hS => by simpa [C] using hS) (inj _).injOn
      _ = m := card_range m
  · simp only [e]; exact loss_antitone u0 k 0
  · rw [e]
    refine loss_eq_zero (fun d S => lt_of_lt_of_le ((hc d S).trans_lt ?_) hm) _ _
    exact card_lt_univ_of_notMem (x := S) (by simp)
  · simp only [e, a, p]
    exact (sum_le_sum fun m _ => loss_le_lost u0 _ _ _).trans (sum_lost_zero u0 hr hc N k 0)

/-! ## Functions of bits -/

open StepwiseSimplification Matrix

variable {n : ℕ}

/-- The parity of the bits of `x` in the set `S`, as a sign. A set of bits is given by the bits that are `1` in `S`. -/
private def sign (S x : Fin n → ZMod 2) : ℝ := ∏ j, if S j = 1 ∧ x j = 1 then -1 else 1

private theorem sign_comm (S x : Fin n → ZMod 2) : sign S x = sign x S := prod_congr rfl fun j _ => by simp only [and_comm]

private theorem sign_add (S T x : Fin n → ZMod 2) : sign (S + T) x = sign S x * sign T x := by
  have key : ∀ a b c : ZMod 2, (if a + b = 1 ∧ c = 1 then (-1 : ℤ) else 1) = (if a = 1 ∧ c = 1 then -1 else 1) * if b = 1 ∧ c = 1 then -1 else 1 := by decide
  rw [sign, sign, sign, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by exact_mod_cast key (S j) (T j) (x j)

private theorem sign_zero (x : Fin n → ZMod 2) : sign 0 x = 1 := by simp [sign]

private theorem exists_flip {S : Fin n → ZMod 2} (h : S ≠ 0) : ∃ g, sign S g = -1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  refine ⟨Pi.single j 1, ?_⟩
  rw [sign, prod_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
  simp [one _ hj]

private theorem sum_sign (S : Fin n → ZMod 2) : ∑ x, sign S x = if S = 0 then (Fintype.card (Fin n → ZMod 2) : ℝ) else 0 := by
  split_ifs with h
  · subst h; simp [sign_zero]
  · obtain ⟨g, hg⟩ := exists_flip h
    have e := Equiv.sum_comp (Equiv.addRight g) (sign S)
    have t (x) : sign S (Equiv.addRight g x) = -sign S x := by
      rw [Equiv.coe_addRight, sign_comm, sign_add, sign_comm x, sign_comm g, hg]; ring
    simp only [t, sum_neg_distrib] at e
    linarith

private theorem add_eq_zero_iff' (x y : Fin n → ZMod 2) : x + y = 0 ↔ x = y := by
  have key : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply, key]

private theorem sum_sign_mul (S T : Fin n → ZMod 2) : ∑ x, sign S x * sign T x = if S = T then (Fintype.card (Fin n → ZMod 2) : ℝ) else 0 := by
  simp only [← sign_add, sum_sign, add_eq_zero_iff']

private theorem sum_sign_mul' (x y : Fin n → ZMod 2) : ∑ S, sign S x * sign S y = if x = y then (Fintype.card (Fin n → ZMod 2) : ℝ) else 0 := by
  simp only [sign_comm _ x, sign_comm _ y, sum_sign_mul]

private theorem card_ne : (Fintype.card (Fin n → ZMod 2) : ℝ) ≠ 0 := by simp

/-- The mean of `f` times the sign for `S`. -/
private noncomputable def coef (f : (Fin n → ZMod 2) → ℝ) (S : Fin n → ZMod 2) : ℝ := mean fun x => f x * sign S x

private theorem sum_coef (f : (Fin n → ZMod 2) → ℝ) (x : Fin n → ZMod 2) : ∑ S, coef f S * sign S x = f x := by
  simp only [coef, mean, div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, sum_sign_mul']
  simp

private theorem sum_coef_sq (f : (Fin n → ZMod 2) → ℝ) : ∑ S, coef f S ^ 2 = mean fun x => f x ^ 2 := by
  have e (S) : coef f S ^ 2 = (∑ x, f x * (coef f S * sign S x)) / Fintype.card (Fin n → ZMod 2) := by
    rw [sq]; change (∑ x, f x * sign S x) / _ * coef f S = _
    rw [div_mul_eq_mul_div, sum_mul]; congr 1; exact sum_congr rfl fun x _ => by ring
  simp only [e, ← sum_div, mean]
  rw [sum_comm]
  simp only [← mul_sum, sum_coef, sq]

private theorem mean_sum (a : (Fin n → ZMod 2) → ℝ) : mean (fun x => ∑ S, a S * sign S x) = a 0 := by
  rw [mean, sum_comm]
  simp only [← mul_sum, sum_sign]
  simp

/-- The projection on the signs for the labels in `C`. -/
private noncomputable def proj (C : Finset (Fin n → ZMod 2)) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ :=
  of fun x y => ∑ S ∈ C, sign S x * sign S y / Fintype.card (Fin n → ZMod 2)

private theorem proj_mulVec (C : Finset (Fin n → ZMod 2)) (a : (Fin n → ZMod 2) → ℝ) :
    proj C *ᵥ (fun x => ∑ S, a S * sign S x) = fun x => ∑ S, if S ∈ C then a S * sign S x else 0 := by
  funext x
  have t (S : Fin n → ZMod 2) : ∑ y, sign S x * sign S y / Fintype.card (Fin n → ZMod 2) * ∑ R, a R * sign R y = a S * sign S x := by
    simp only [mul_sum]
    rw [sum_comm]
    have q (R : Fin n → ZMod 2) : ∑ y, sign S x * sign S y / Fintype.card (Fin n → ZMod 2) * (a R * sign R y) =
        sign S x * a R / Fintype.card (Fin n → ZMod 2) * ∑ y, sign S y * sign R y := by
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    simp only [q, sum_sign_mul]
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
    field_simp [card_ne (n := n)]
  simp only [mulVec, dotProduct, proj, of_apply, sum_mul]
  rw [sum_comm, sum_ite_mem, univ_inter]
  exact sum_congr rfl fun S _ => t S

private theorem proj_univ : proj (univ : Finset (Fin n → ZMod 2)) = 1 := by
  ext x y
  simp only [proj, of_apply, ← sum_div, sum_sign_mul', one_apply]
  split_ifs <;> simp

private theorem proj_facts (C : Finset (Fin n → ZMod 2)) : (proj C)ᵀ = proj C ∧ proj C * proj C = proj C ∧ (proj C).rank ≤ #C := by
  refine ⟨by ext x y; simp only [proj, transpose_apply, of_apply]; exact sum_congr rfl fun S _ => by ring, ?_, ?_⟩
  · ext x z
    have col : (fun y => proj C y z) = fun y => ∑ S, (if S ∈ C then sign S z / Fintype.card (Fin n → ZMod 2) else 0) * sign S y := by
      funext y
      simp only [proj, of_apply, ite_mul, zero_mul, sum_ite_mem, univ_inter]
      exact sum_congr rfl fun S _ => by ring
    have := congrFun (proj_mulVec C fun S => if S ∈ C then sign S z / Fintype.card (Fin n → ZMod 2) else 0) x
    rw [← col] at this
    refine this.trans (Eq.trans ?_ (congrFun col x).symm)
    exact sum_congr rfl fun S _ => by split_ifs <;> simp
  · have e : proj C = (of fun (x : Fin n → ZMod 2) (S : C) => sign S.1 x) * of fun (S : C) (y : Fin n → ZMod 2) => sign S.1 y / Fintype.card (Fin n → ZMod 2) := by
      ext x y
      simp only [proj, mul_apply, of_apply]
      rw [← sum_coe_sort C]; exact sum_congr rfl fun S _ => by ring
    rw [e]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp))

private theorem productEstimate_eq (f : ℕ → (Fin n → ZMod 2) → ℝ) (C : ℕ → Finset (Fin n → ZMod 2)) (k : ℕ) :
    productEstimate f (fun i => proj (C i)) k = fun x => ∑ S, coefficients (fun i => coef (f i)) C k S * sign S x := by
  induction k with
  | zero => funext x; simp [productEstimate, coefficients, sign_zero]
  | succ k ih =>
    have e : f k * productEstimate f (fun i => proj (C i)) k =
        fun x => ∑ T, (∑ S, coef (f k) (T - S) * coefficients (fun i => coef (f i)) C k S) * sign T x := by
      funext x
      rw [Pi.mul_apply, ih, ← sum_coef (f k) x, sum_mul_sum, sum_comm]
      simp only [sum_mul]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight S)]
      refine sum_congr rfl fun R _ => ?_
      rw [Equiv.coe_addRight, add_sub_cancel_right, sign_add]; ring
    rw [productEstimate, e, proj_mulVec]
    funext x
    refine sum_congr rfl fun S _ => ?_
    rw [coefficients]; split_ifs <;> simp

private theorem prod_eq (f : ℕ → (Fin n → ZMod 2) → ℝ) (k : ℕ) :
    ∏ i ∈ range k, f i = fun x => ∑ S, coefficients (fun i => coef (f i)) (fun _ => univ) k S * sign S x := by
  rw [← productEstimate_eq, proj_univ]
  induction k with
  | zero => rfl
  | succ k ih => rw [productEstimate, ← ih, one_mulVec, prod_range_succ, mul_comm]

/-- The mean squared error of the step by step estimate of the mean of a product of `k` factors over all inputs. -/
@[expose] public noncomputable def productError {X : Type*} [Fintype X] (μ : Measure Ω) (F : ℕ → Ω → X → ℝ) (P : ℕ → Matrix X X ℝ) (k : ℕ) : ℝ :=
  ∫ ω, (mean (∏ i ∈ range k, F i ω) - mean (productEstimate (fun i => F i ω) P k)) ^ 2 ∂μ

/-- The mean squared error of an estimate from the product at **one** input that is drawn uniformly. With `m` independent inputs it is `1 / m` of this. -/
@[expose] public noncomputable def sampleError {X : Type*} [Fintype X] (μ : Measure Ω) (F : ℕ → Ω → X → ℝ) (k : ℕ) : ℝ :=
  ∫ ω, mean (fun x => ((∏ i ∈ range k, F i ω) x - mean (∏ i ∈ range k, F i ω)) ^ 2) ∂μ

variable {F : ℕ → Ω → (Fin n → ZMod 2) → ℝ} {b : ℕ → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem randomCoefficients (h : RandomFactors μ F b)
    (shift : ∀ i g x y, ∫ ω, F i ω (x + g) * F i ω (y + g) ∂μ = ∫ ω, F i ω x * F i ω y ∂μ) : RandomCoefficients μ fun i ω => coef (F i ω) := by
  have mc : Measurable (coef : ((Fin n → ZMod 2) → ℝ) → _) := by
    refine measurable_pi_lambda _ fun S => ?_
    simp only [coef, mean]; fun_prop
  refine ⟨fun i => mc.comp (h.measurable i), fun i S => ?_, h.indep.comp (fun _ => coef) fun _ => mc, fun i S T ne => ?_⟩
  · simp only [coef, mean, div_eq_mul_inv]
    exact (memLp_finsetSum _ fun x _ => (h.memLp i x).mul_const _).mul_const _
  · obtain ⟨g, hg⟩ := exists_flip (S := S + T) fun e => ne ((add_eq_zero_iff' S T).1 e)
    have int (x y) : Integrable (fun ω => F i ω x * F i ω y * (sign S x * sign T y)) μ := ((h.memLp i x).integrable_mul (h.memLp i y)).mul_const _
    have e (ω) : coef (F i ω) S * coef (F i ω) T = (∑ x, ∑ y, F i ω x * F i ω y * (sign S x * sign T y)) / (Fintype.card (Fin n → ZMod 2) : ℝ) ^ 2 := by
      simp only [coef, mean]
      rw [div_mul_div_comm, sum_mul_sum, sq]; congr 1
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    simp only [e]
    rw [integral_div, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => int x y]
    simp only [integral_finsetSum _ fun y _ => int _ y, integral_mul_const]
    set K := fun x y => ∫ ω, F i ω x * F i ω y ∂μ with hK
    have flip : ∑ x, ∑ y, K x y * (sign S x * sign T y) = -∑ x, ∑ y, K x y * (sign S x * sign T y) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight g)]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp (Equiv.addRight g), ← sum_neg_distrib]
      refine sum_congr rfl fun y _ => ?_
      have s1 : sign S (x + g) * sign T (y + g) = -(sign S x * sign T y) := by
        rw [sign_comm S, sign_comm T, sign_add, sign_add, sign_comm x, sign_comm y, sign_comm g S, sign_comm g T]
        rw [sign_add] at hg
        linear_combination (sign S x * sign T y) * hg
      simp only [Equiv.coe_addRight, hK, shift, s1]; ring
    rw [show ∑ x, ∑ y, K x y * (sign S x * sign T y) = 0 by linarith, zero_div]

private theorem integral_prod_sq (h : RandomFactors μ F b) (k : ℕ) (x : Fin n → ZMod 2) :
    Integrable (fun ω => (∏ i ∈ range k, F i ω) x ^ 2) μ ∧ ∫ ω, (∏ i ∈ range k, F i ω) x ^ 2 ∂μ = ∏ i ∈ range k, ∫ ω, F i ω x ^ 2 ∂μ := by
  have ind : iIndepFun (fun i ω => F i ω x ^ 2) μ := h.indep.comp (fun _ f => f x ^ 2) fun _ => by fun_prop
  have e (k ω) : (∏ i ∈ range k, F i ω) x ^ 2 = ∏ i ∈ range k, F i ω x ^ 2 := by rw [Finset.prod_apply, prod_pow]
  simp only [e]
  induction k with
  | zero => simp
  | succ k ih =>
    have i2 : IndepFun (fun ω => ∏ i ∈ range k, F i ω x ^ 2) (fun ω => F k ω x ^ 2) μ := by
      have := ind.indepFun_prod_range_succ (fun i => ((measurable_pi_apply x).comp (h.measurable i)).pow_const 2) k
      convert this using 1; funext ω; rw [Finset.prod_apply]
    simp only [prod_range_succ]
    exact ⟨i2.integrable_mul ih.1 (h.memLp k x).integrable_sq, by
      rw [i2.integral_fun_mul_eq_mul_integral ih.1.1 (h.memLp k x).integrable_sq.1, ih.2]⟩

omit [IsProbabilityMeasure μ] in
private theorem mean_sq_sub (f : (Fin n → ZMod 2) → ℝ) : mean (fun x => (f x - mean f) ^ 2) = mean (fun x => f x ^ 2) - mean f ^ 2 := by
  have c := card_ne (n := n)
  have e (x) : (f x - mean f) ^ 2 = f x ^ 2 - 2 * mean f * f x + mean f ^ 2 := by ring
  have m : ∑ x, f x = mean f * Fintype.card (Fin n → ZMod 2) := by rw [mean]; field_simp
  rw [mean.eq_def (fun x => (f x - mean f) ^ 2), mean.eq_def fun x => f x ^ 2]
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, m, sum_const, card_univ, nsmul_eq_mul]
  field_simp; ring

/-- **One sample has a mean squared error of at most the product of the mean squares of the factors.** -/
public theorem sampleError_le (h : RandomFactors μ F b) (k : ℕ) : sampleError μ F k ≤ ∏ i ∈ range k, b i := by
  have c : (0 : ℝ) < Fintype.card (Fin n → ZMod 2) := by positivity
  have i1 : Integrable (fun ω => mean fun x => (∏ i ∈ range k, F i ω) x ^ 2) μ := by
    simp only [mean]; exact (integrable_finsetSum _ fun x _ => (integral_prod_sq h k x).1).div_const _
  calc sampleError μ F k ≤ ∫ ω, mean (fun x => (∏ i ∈ range k, F i ω) x ^ 2) ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_) i1 (Filter.Eventually.of_forall fun ω => ?_)
        · exact div_nonneg (sum_nonneg fun x _ => sq_nonneg _) c.le
        · simp only [mean_sq_sub]; linarith [sq_nonneg (mean (∏ i ∈ range k, F i ω))]
    _ ≤ _ := by
        simp only [mean]
        rw [integral_div, integral_finsetSum _ fun x _ => (integral_prod_sq h k x).1, div_le_iff₀ c]
        calc _ ≤ ∑ _x : Fin n → ZMod 2, ∏ i ∈ range k, b i := sum_le_sum fun x _ => by
              rw [(integral_prod_sq h k x).2]; exact prod_le_prod (fun i _ => integral_nonneg fun ω => sq_nonneg _) fun i _ => h.sq_le i x
          _ = _ := by simp [mul_comm]

/-- **The errors over all budgets add up to at most the error of one sample.** Let the second moments of the factors not change if all inputs are shifted. Then for each
budget `m` there are projections of rank at most `m`, chosen from the laws of the factors alone, such that the mean squared error does not grow with `m`, is `0` from
`m = 2 ^ n` on, adds up over `m = 1, 2, …` to at most the error of one sample, and is for each `m` at most that of `m` samples. -/
public theorem exists_estimates (h : RandomFactors μ F b) (shift : ∀ i g x y, ∫ ω, F i ω (x + g) * F i ω (y + g) ∂μ = ∫ ω, F i ω x * F i ω y ∂μ) (k : ℕ) :
    ∃ P : ℕ → ℕ → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ, (∀ m i, (P m i)ᵀ = P m i ∧ P m i * P m i = P m i ∧ (P m i).rank ≤ m) ∧
      (Antitone fun m => productError μ F (P m) k) ∧ (∀ m, 2 ^ n ≤ m → productError μ F (P m) k = 0) ∧
      (Summable fun m => productError μ F (P (m + 1)) k) ∧ ∑' m, productError μ F (P (m + 1)) k ≤ sampleError μ F k ∧
      ∀ m, 0 < m → productError μ F (P m) k ≤ sampleError μ F k / m := by
  have hc := randomCoefficients h shift
  obtain ⟨C, card, anti, exact0, sum⟩ := exists_labels hc k
  have e (m) : productError μ F (fun i => proj (C m i)) k = coefficientError μ (fun i ω => coef (F i ω)) (C m) k := by
    simp only [productError, coefficientError, productEstimate_eq, prod_eq, mean_sum]
  have one (i : ℕ) (x) : ∫ ω, F i ω x ^ 2 ∂μ = ∑ S, ∫ ω, coef (F i ω) S ^ 2 ∂μ := by
    have s (y) : ∫ ω, F i ω y ^ 2 ∂μ = ∫ ω, F i ω x ^ 2 ∂μ := by
      have := shift i (y - x) x x
      simp only [add_sub_cancel, ← sq] at this; exact this
    rw [← integral_finsetSum _ fun S _ => (hc.memLp i S).integrable_sq]
    simp only [sum_coef_sq, mean]
    rw [integral_div, integral_finsetSum _ fun y _ => (h.memLp i y).integrable_sq]
    simp only [s, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have rhs : ∏ i ∈ range k, ∑ S, ∫ ω, coef (F i ω) S ^ 2 ∂μ - ∫ ω, coefficients (fun i => coef (F i ω)) (fun _ => univ) k 0 ^ 2 ∂μ = sampleError μ F k := by
    have m0 (ω) : coefficients (fun i => coef (F i ω)) (fun _ => univ) k 0 = mean (∏ i ∈ range k, F i ω) := by rw [prod_eq, mean_sum]
    have i1 : Integrable (fun ω => mean fun x => (∏ i ∈ range k, F i ω) x ^ 2) μ := by
      simp only [mean]; exact (integrable_finsetSum _ fun x _ => (integral_prod_sq h k x).1).div_const _
    have i2 : Integrable (fun ω => mean (∏ i ∈ range k, F i ω) ^ 2) μ := by
      have := memLp_backward hc k (fun _ => univ) le_rfl 0
      simp only [← coefficients_eq, m0] at this; exact this.integrable_sq
    simp only [sampleError, mean_sq_sub, m0]
    rw [integral_sub i1 i2]; congr 1
    simp only [mean]
    rw [integral_div, integral_finsetSum _ fun x _ => (integral_prod_sq h k x).1]
    simp only [(integral_prod_sq h k _).2, one, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have nn (m) : 0 ≤ coefficientError μ (fun i ω => coef (F i ω)) (C m) k := integral_nonneg fun ω => sq_nonneg _
  simp only [rhs] at sum
  refine ⟨fun m i => proj (C m i), fun m i => ⟨(proj_facts _).1, (proj_facts _).2.1, (proj_facts _).2.2.trans (card m i)⟩, ?_, fun m hm => ?_, ?_, ?_, fun m m0 => ?_⟩
  · simp only [e]; exact anti
  · rw [e]; exact exact0 m (by simpa [ZMod.card] using hm)
  · simp only [e]; exact summable_of_sum_range_le (fun m => nn _) sum
  · simp only [e]; exact Real.tsum_le_of_sum_range_le (fun m => nn _) sum
  · rw [e, le_div_iff₀ (by exact_mod_cast m0), mul_comm]
    refine le_trans ?_ (sum m)
    calc _ = ∑ _j ∈ range m, coefficientError μ (fun i ω => coef (F i ω)) (C m) k := by simp
      _ ≤ _ := sum_le_sum fun j hj => anti (Nat.succ_le_of_lt (mem_range.1 hj))

end AISafetyAtlas.Learning.ErrorOverAllBudgets
